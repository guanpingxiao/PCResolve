## @package pcresolve.flow.transfer._value_dedup
#  Deduplicate value records without quadratic membership scans.
#
#
#  Abstract values are dictionaries with nested evidence, so list membership
#  compares whole structures.  A structural key keeps the first-occurrence
#  order while turning one deduplication pass into a single hash lookup.
#  抽象值是带嵌套证据的字典，列表成员判断会比较整个结构；结构键在保留首次
#  出现顺序的同时，把一次去重变成单次哈希查找。


## A value has no structural key and needs the linear fallback.
## 值没有结构键，需要使用线性回退。
class _Unfreezable(Exception):
    pass


_LINEAR_UNIQUE_LIMIT = 256


## Build a hashable structural key that matches dictionary/list equality.
## 构造与字典/列表相等语义一致的可哈希结构键。
#
#  Dict keys are compared by equality order-independently, lists and tuples
#  stay distinct, and sets compare without an order.
#  字典键按相等语义无序比较，列表与元组保持区分，集合比较不依赖顺序。
#
#  @param value Value record, nested container or scalar.
#  @return Hashable key, or raise _Unfreezable for unsupported objects.
def _freeze(value):
    if value is None or isinstance(value, (str, bytes, bool, int, float)):
        return value
    if isinstance(value, dict):
        return ('dict', frozenset(
            (_freeze(key), _freeze(item)) for key, item in value.items()))
    if isinstance(value, list):
        return ('list', tuple(_freeze(item) for item in value))
    if isinstance(value, tuple):
        return ('tuple', tuple(_freeze(item) for item in value))
    if isinstance(value, (set, frozenset)):
        return ('set', frozenset(_freeze(item) for item in value))
    raise _Unfreezable()


## Deduplicate values while keeping their first occurrence order.
## 对值去重并保留首次出现的顺序。
#
#  Small lists keep the linear scan because structural hashing costs more than
#  a few direct comparisons; larger lists use structural keys.  Values without
#  a structural key fall back to linear membership so unusual objects keep
#  their original comparison behavior.
#  小列表保留线性扫描，因为结构哈希比少量直接比较更贵；较大的列表使用结构键。
#  没有结构键的值回退到线性成员判断，使特殊对象保持原有比较行为。
#
#  @param values Iterable of records whose duplicates are dropped.
#  @return Unique values in their original order.
def unique_values(values):
    items = list(values)
    if len(items) <= _LINEAR_UNIQUE_LIMIT:
        return _linear_unique(items)
    result = []
    seen = set()
    for value in items:
        try:
            key = _freeze(value)
        except _Unfreezable:
            return _linear_unique(items)
        if key in seen:
            continue
        seen.add(key)
        result.append(value)
    return result


## Deduplicate by equality for values without a structural key.
## 对没有结构键的值按相等语义去重。
#
#  @param values Materialized values whose duplicates are dropped.
#  @return Unique values in their original order.
def _linear_unique(values):
    result = []
    for value in values:
        if value not in result:
            result.append(value)
    return result
