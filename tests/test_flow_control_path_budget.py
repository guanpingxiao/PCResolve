## @package tests.test_flow_control_path_budget
#  Branch-heavy functions stop at the bounded control-path set.

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.transfer._summary_support import _CONTROL_PATH_LIMIT


def _write_branchy_entry(directory, branches):
    parameters = ', '.join('a%d' % index for index in range(branches))
    lines = ['def entry(%s):' % parameters, '    value = 0']
    for index in range(branches):
        lines.extend(['    if a%d:' % index, '        value = %d' % index])
    lines.append('    return value')
    (directory / 'main.py').write_text('\n'.join(lines) + '\n', encoding='utf-8')


def test_branch_heavy_entry_records_a_control_path_budget(tmp_path):
    _write_branchy_entry(tmp_path, 24)
    analyzer = FlowAnalyzer(project_root=tmp_path)
    result = analyzer.analyze(FunctionRef(module='main', qualname='entry'), max_depth=1)
    budget = [boundary for boundary in result.boundaries
              if boundary.get('reason') == 'control_path_budget']
    assert budget
    assert all(boundary.get('path_limit') == _CONTROL_PATH_LIMIT for boundary in budget)


def test_small_entry_does_not_hit_the_control_path_budget(tmp_path):
    _write_branchy_entry(tmp_path, 2)
    analyzer = FlowAnalyzer(project_root=tmp_path)
    result = analyzer.analyze(FunctionRef(module='main', qualname='entry'), max_depth=1)
    assert not [boundary for boundary in result.boundaries
                if boundary.get('reason') == 'control_path_budget']
