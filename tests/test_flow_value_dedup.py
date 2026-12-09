## @package tests.test_flow_value_dedup
#  Value deduplication keeps order and equality semantics without quadratic scans.

from pcresolve.flow.transfer._value_dedup import unique_values


def test_deduplicates_nested_records_in_first_occurrence_order():
    first = {'kind': 'call_result', 'evidence': [{'path': 'a.py', 'lineno': 3}],
             'conditions': [{'test': {'lineno': 2}, 'branch': True}]}
    duplicate = {'conditions': [{'branch': True, 'test': {'lineno': 2}}],
                 'evidence': [{'lineno': 3, 'path': 'a.py'}], 'kind': 'call_result'}
    other = {'kind': 'parameter'}
    assert unique_values([first, duplicate, other, first]) == [first, other]


def test_list_and_tuple_values_remain_distinct():
    assert unique_values([[1, 2], (1, 2), [1, 2]]) == [[1, 2], (1, 2)]


def test_scalar_membership_semantics_are_preserved():
    assert unique_values([True, 1, 1.0]) == [True]
    assert unique_values([0, False]) == [0]


def test_nan_values_follow_list_membership_semantics():
    first = float('nan')
    second = float('nan')
    assert len(unique_values([first, second])) == 2
    assert unique_values([first, first]) == [first]


def test_unhashable_objects_fall_back_to_equality():
    class Value:
        __hash__ = None

        def __init__(self, number):
            self.number = number

        def __eq__(self, other):
            return isinstance(other, Value) and other.number == self.number

    first = Value(1)
    duplicate = Value(1)
    other = Value(2)
    assert unique_values([first, duplicate, other]) == [first, other]

def test_large_value_sets_use_structural_deduplication():
    values = [{'index': index, 'evidence': [{'lineno': index}]}
              for index in range(300)]
    values.extend([{'evidence': [{'lineno': 0}], 'index': 0},
                   {'index': 150, 'evidence': [{'lineno': 150}]}])
    result = unique_values(values)
    assert len(result) == 300
    assert result[0] == {'index': 0, 'evidence': [{'lineno': 0}]}
    assert result[-1] == {'index': 299, 'evidence': [{'lineno': 299}]}
