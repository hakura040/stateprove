"""Run from repository root after building the Playground."""
from pathlib import Path
from playwright.sync_api import sync_playwright

source = Path('examples/payment-checkout.dpp').read_text()
url = Path('packages/playground/index.html').resolve().as_uri()
with sync_playwright() as pw:
    browser = pw.chromium.launch()
    for lang in ['ja', 'en']:
        errors = []
        page = browser.new_page()
        page.on('pageerror', lambda e: errors.append(str(e)))
        page.goto(url + '?lang=' + lang)
        page.wait_for_timeout(350)
        page.fill('#editor', source)
        page.wait_for_timeout(400)
        saved = """() => [!!localStorage.stateprove_playground_draft_v2,
                    !!localStorage.stateprove_playground_history_v1, !!location.hash]"""
        assert page.evaluate(saved) == [False,False,False]
        page.once('dialog', lambda d: d.dismiss())
        page.click('#shareBtn', timeout=4000)
        assert '#' not in page.url
        page.click('#historyBtn')
        page.check('#modelStorage')
        page.click('#saveSnapBtn')
        page.click('#closeHistoryBtn')
        page.fill('#editor', source+'\n// sample')
        page.wait_for_timeout(400)
        page.once('dialog', lambda d: d.accept())
        page.click('#shareBtn')
        page.wait_for_function('!!location.hash', timeout=4000)
        assert page.evaluate(saved) == [True,True,True]
        other = browser.new_page()
        other.add_init_script('window.started=0; window.Worker=class extends Worker {constructor(...a){super(...a);started++}}')
        other.goto(page.url)
        other.wait_for_function("document.querySelector('#editor').value.includes('// sample')",timeout=4000)
        other.wait_for_timeout(500)
        assert other.evaluate('started') == 0
        other.close()
        page.click('#historyBtn')
        page.once('dialog',lambda d:d.accept())
        page.click('#eraseModels')
        page.wait_for_timeout(400)
        assert page.evaluate(saved) == [False,False,False]
        assert page.input_value('#editor') == ''
        assert not errors, errors
        page.close()
        print(lang, 'privacy checks passed')
    browser.close()
