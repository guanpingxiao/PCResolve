## @package pcresolve.callgraph.hierarchy
#  Index static class hierarchies.
#
#
#  Cache C3 orders per concrete class and preserve unknown ancestry as a boundary.
#  按具体类缓存 C3 顺序，保留未知祖先形成的解析边界。



from collections import Counter, defaultdict, deque


# Keep object in the merge to detect inconsistent explicit object precedence.
# 在合并时保留 object，以发现显式 object 顺序造成的冲突。
OBJECT = object()


## Merge parent orders and the declared base order without revisiting consumed tails.
## 合并父类线性序列和声明顺序，避免重复扫描已消费的尾部。
#
#  @param parents Immediate bases in source order.
#  @param orders Completed linearizations including the object sentinel.
#  @param budget Build work budget.
#  @return Merged ancestors or an empty tuple on conflict.
def _merge(parents, orders, budget):
    if len(parents) == 1:
        return orders[parents[0]]
    sequences = [deque(orders[p]) for p in parents] + [deque(parents)]
    tails = Counter(item for seq in sequences for item in list(seq)[1:])
    result = []
    while any(sequences):
        budget.checkpoint(len(sequences))
        head = next((s[0] for s in sequences if s and not tails[s[0]]), None)
        if head is None:
            return ()
        result.append(head)
        for seq in sequences:
            if seq and seq[0] is head:
                seq.popleft()
                if seq:
                    tails[seq[0]] -= 1
    return tuple(result)


## Build-local class lookup using lexical definition identities.
## 本次构图的类查找，以词法定义身份区分同名类。
class Hierarchy:
    ## Process bases before children, leaving cycles and their dependents incomplete.
    ## 从基类到派生类处理，环及依赖环的类保持不完整。
    #
    #  @param data Collected definition bodies.
    #  @param resolve_base Lexical and import lookup for one base expression.
    #  @param named_class Stable class binding for the root of an attribute write.
    #  @param budget Shared analysis budget.
    #  @return None
    def __init__(self, data, resolve_base, named_class, budget):
        self.bodies = data.bodies
        self.orders = {OBJECT: (OBJECT,)}
        self.overrides = defaultdict(set)
        self.custom_protocol = set()
        self.budget = budget
        self.cache = {}
        self.replacements = defaultdict(dict)
        for roots in data.modules.values():
            for root in roots:
                self._writes(root, named_class)
        parents = {}
        children = defaultdict(list)
        pending = {}
        for body in data.bodies.values():
            self._writes(body, named_class)
            if body.kind != 'class':
                continue
            budget.checkpoint()
            if body.class_keywords:
                self.custom_protocol.add(body)
            bases = tuple(resolve_base(body, expr) for expr in body.bases) or (OBJECT,)
            parents[body] = bases
            pending[body] = sum(p is not OBJECT for p in bases)
            for base in bases:
                if base is not None and base is not OBJECT:
                    children[base].append(body)

        ready = deque(c for c in parents if not pending[c])
        while ready:
            body = ready.popleft()
            bases = parents[body]
            budget.checkpoint()
            if len(set(bases)) == len(bases) and all(self.orders.get(p) for p in bases):
                order = _merge(bases, self.orders, budget)
                if order:
                    budget.checkpoint(len(order))
                    self.orders[body] = (body,) + order
                    for base in order[:-1]:
                        self.overrides[base].update(body.children)
                        self.overrides[base].update(body.blocked)
                        self.overrides[base].update(body.imports)
            for child in children[body]:
                if body in self.custom_protocol:
                    self.custom_protocol.add(child)
                pending[child] -= 1
                if not pending[child]:
                    ready.append(child)

    ## Index explicit writes through stable class names, including import aliases.
    ## 索引通过稳定类名及导入别名发生的显式改写。
    #
    #  @param scope Scope containing writes.
    #  @param named_class Resolve a class name in this scope.
    #  @return None
    def _writes(self, scope, named_class):
        for root, name in scope.writes:
            self.budget.checkpoint()
            body = named_class(scope, root)
            if body:
                self.replacements[name].setdefault(scope, set()).add(body)

    ## Share lookups only when the same lexical replacements apply.
    ## 仅当词法环境中的改写证据相同时才共享查找结果。
    #
    #  @param context Caller scope.
    #  @param body Starting class.
    #  @param name Requested method.
    #  @param skip Start after the lexical class for zero-argument super.
    #  @return Defining method scopes and an optional lookup boundary.
    def find(self, context, body, name, skip=False):
        masked = frozenset()
        writes = self.replacements.get(name)
        if writes:
            while context:
                if context in writes:
                    masked = masked.union(writes[context])
                context = context.parent
        key = body, name, skip, masked
        if key not in self.cache:
            self.cache[key] = self._find(*key)
        return self.cache[key]

    ## Stop at the first binding, including a descriptor or a known replacement.
    ## 首个绑定即停止，包括描述符和已知改写。
    #
    #  @param body Starting class.
    #  @param name Requested method.
    #  @param skip Start after the lexical class for zero-argument super.
    #  @param masked Classes with a visible replacement.
    #  @return Defining method scopes and an optional lookup boundary.
    def _find(self, body, name, skip, masked):
        order = self.orders.get(body)
        # Even incomplete hierarchies retain their unambiguous direct members.
        # 层次不完整时仍保留明确的直接成员。
        sequence = order or (body,)
        for index, owner in enumerate(sequence):
            if owner is OBJECT or (skip and not index):
                continue
            self.budget.checkpoint()
            symbol = owner.owner.qualname.rsplit('.', 1)[-1]
            if (owner in masked or (symbol, name) in owner.parent.writes
                    or name in owner.blocked or name in owner.imports):
                return (), 'shadowed'
            members = owner.children.get(name)
            if members:
                methods = tuple(self.bodies[d] for d in members)
                if any(m.kind != 'function' or m.descriptor == 'property' for m in methods):
                    return (), 'dynamic_receiver'
                return methods, None
        return (), 'missing' if order else 'incomplete_mro'
