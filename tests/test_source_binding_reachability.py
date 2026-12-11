## @package tests.test_source_binding_reachability

from textwrap import dedent
import sys

import pytest

from pcresolve.flow.proofs.namespaces.source._source_bindings import SourceBindingResolver
from pcresolve.flow.proofs.protocols._source_protocols import SourceProtocolResolver


@pytest.mark.parametrize(
    ('target_version', 'binding_is_known'),
    [
        pytest.param((3, 8, 18), True, id='inactive-dynamic-branch'),
        pytest.param((3, 6, 15), False, id='active-dynamic-branch'),
        pytest.param(None, False, id='unknown-target-version'),
    ],
)
def test_source_binding_checks_only_reachable_version_branches(
    tmp_path, target_version, binding_is_known
):
    (tmp_path / 'example.py').write_text(
        dedent('''\
            import sys as runtime

            if runtime.version_info[:2] >= (3, 7):
                def public():
                    return 1
            else:
                globals().update(replacements)
                public = replacement
            '''),
        encoding='utf-8',
    )
    options = {} if target_version is None else {'target_python_version': target_version}
    fact = SourceBindingResolver([tmp_path], **options).resolve('example', 'public')

    if binding_is_known:
        assert fact is not None
        assert fact['target']['qualname'] == 'public'
        assert fact['may_be_unbound'] is False
    else:
        assert fact is None


def test_rebound_version_module_keeps_both_branches(tmp_path):
    (tmp_path / 'example.py').write_text(
        dedent('''\
            import sys as runtime
            runtime = other
            if runtime.version_info[:2] >= (3, 7):
                def public():
                    return 1
            else:
                globals().update(replacements)
            '''),
        encoding='utf-8',
    )
    resolver = SourceBindingResolver([tmp_path], target_python_version=(3, 8, 18))
    assert resolver.resolve('example', 'public') is None


@pytest.mark.parametrize('setup', [
    'if flag:\n    import sys as runtime\n',
    'import sys as runtime\ndel runtime\n',
    'import sys as runtime\nruntime.version_info = custom_version\n',
    'import sys as runtime\nsetattr(runtime, "version_info", custom_version)\n',
    'import sys as runtime\nsaved = runtime\nsaved.version_info = custom_version\n',
    'import sys as runtime\ntry:\n    raise Exception()\nexcept Exception as runtime:\n    pass\n',
])
def test_uncertain_version_source_keeps_both_branches(tmp_path, setup):
    (tmp_path / 'example.py').write_text(
        setup + 'if runtime.version_info[:2] >= (3, 7):\n'
        '    def public(): pass\n'
        'else:\n    globals().update(replacements)\n',
        encoding='utf-8',
    )
    resolver = SourceBindingResolver([tmp_path], target_python_version=(3, 8, 18))
    assert resolver.resolve('example', 'public') is None


@pytest.mark.skipif(sys.version_info < (3, 10), reason='Pattern matching requires Python 3.10')
@pytest.mark.parametrize('pattern', ['runtime', '[*runtime]', '{"x": _, **runtime}'])
def test_pattern_capture_of_version_module_keeps_both_branches(tmp_path, pattern):
    (tmp_path / 'example.py').write_text(
        'import sys as runtime\nmatch replacement:\n    case ' + pattern + ':\n        pass\n'
        'if runtime.version_info[:2] >= (3, 7):\n'
        '    def public(): pass\n'
        'else:\n    globals().update(replacements)\n',
        encoding='utf-8',
    )
    resolver = SourceBindingResolver([tmp_path], target_python_version=(3, 10, 0))
    assert resolver.resolve('example', 'public') is None


def test_version_import_after_condition_keeps_both_branches(tmp_path):
    (tmp_path / 'example.py').write_text(
        'if runtime.version_info[:2] >= (3, 7):\n'
        '    def public(): pass\n'
        'else:\n    globals().update(replacements)\n'
        'import sys as runtime\n',
        encoding='utf-8',
    )
    resolver = SourceBindingResolver([tmp_path], target_python_version=(3, 8, 18))
    assert resolver.resolve('example', 'public') is None


def test_disjoint_wildcard_preserves_version_conditions(tmp_path):
    (tmp_path / 'other.py').write_text('__all__ = ["other"]\nother = 1\n', encoding='utf-8')
    (tmp_path / 'example.py').write_text(
        'import sys as runtime\nfrom other import *\n'
        'if runtime.version_info[:2] >= (3, 7):\n'
        '    def public(): return "new"\n'
        'else:\n    globals().update(replacements)\n', encoding='utf-8')
    resolver = SourceBindingResolver([tmp_path], target_python_version=(3, 8, 18))
    assert resolver.resolve('example', 'public')['target']['qualname'] == 'public'


@pytest.mark.parametrize(
    ('during_import', 'binding_is_known'),
    [
        pytest.param('', True, id='factory-not-called'),
        pytest.param('make_installer()', True, id='inner-function-not-called'),
        pytest.param('make_installer()()', False, id='inner-function-called'),
        pytest.param(
            'def other(value=make_installer()()):\n    return value',
            False,
            id='inner-function-called-in-default',
        ),
    ],
)
def test_source_binding_tracks_when_nested_function_body_runs(
    tmp_path, during_import, binding_is_known
):
    source = dedent('''\
        def public():
            return 1

        def make_installer():
            def install():
                exec('global public; public = None')
            return install
        ''')
    (tmp_path / 'example.py').write_text(source + during_import + '\n', encoding='utf-8')
    fact = SourceBindingResolver([tmp_path]).resolve('example', 'public')

    if binding_is_known:
        assert fact is not None
        assert fact['target']['qualname'] == 'public'
    else:
        assert fact is None


def test_deferred_factory_reference_in_another_uninvoked_function(tmp_path):
    (tmp_path / 'example.py').write_text(dedent('''\
        def public():
            return 1

        def make_installer():
            def install():
                exec('global public; public = None')
            return install

        def another_factory():
            def decorator():
                return make_installer()()
            return decorator
        '''), encoding='utf-8')
    fact = SourceBindingResolver([tmp_path]).resolve('example', 'public')
    assert fact is not None
    assert fact['target']['qualname'] == 'public'


@pytest.mark.parametrize(('invocation', 'binding_is_known'), [
    ('', True),
    ('install()', False),
    ('callback = install', False),
    ('def another(value=install()): pass', False),
])
def test_source_binding_tracks_direct_function_execution(tmp_path, invocation, binding_is_known):
    (tmp_path / 'example.py').write_text(
        'def public(): return 1\n'
        'def install():\n    exec("global public; public = None")\n' + invocation + '\n',
        encoding='utf-8',
    )
    fact = SourceBindingResolver([tmp_path]).resolve('example', 'public')
    assert (fact is not None) is binding_is_known


def test_nested_function_default_executes_when_factory_is_called(tmp_path):
    (tmp_path / 'example.py').write_text(dedent('''\
        def public(): return 1
        def make_installer():
            def install(value=exec('global public; public = None')):
                pass
            return install
        make_installer()
        '''), encoding='utf-8')
    assert SourceBindingResolver([tmp_path]).resolve('example', 'public') is None


def test_target_version_reaches_the_source_protocol_resolver(tmp_path):
    from pcresolve import FlowAnalyzer

    (tmp_path / 'example.py').write_text(dedent('''\
        import sys
        if sys.version_info[:2] >= (3, 7):
            def probe(value):
                try:
                    iter(value)
                except TypeError:
                    return False
                return True
        else:
            globals().update(replacements)
        '''), encoding='utf-8')
    reader = SourceProtocolResolver(
        [tmp_path], analyzer_factory=FlowAnalyzer, target_python_version=(3, 8, 18)
    )
    assert reader.iterability('example', 'probe') is not None


def test_flow_analyzer_accepts_an_explicit_target_version(tmp_path):
    from pcresolve import FlowAnalyzer

    analyzer = FlowAnalyzer(project_root=tmp_path, target_python_version=(3, 8, 18))
    assert analyzer.target_python_version == (3, 8, 18)
