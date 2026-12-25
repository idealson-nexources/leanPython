// browser.js URL OUT_DIR: Odoo in a real Chromium: login, every application of the home menu, its first record,
// a customer and a quotation typed in by hand, a purchase in the shop as a visitor. Any error shown or logged by the page counts.
const { chromium } = require('playwright'); const fs = require('fs')
const [url, out] = process.argv.slice(2); fs.mkdirSync(out, { recursive: true })
const res = {}, errors = []
const T = 240000, t0 = Date.now(), at = () => ((Date.now() - t0) / 1000).toFixed(0)
;(async () => {
  const b = await chromium.launch(), c = await b.newContext({ viewport: { width: 1400, height: 900 }, locale: 'en-US' }), p = await c.newPage()
  p.setDefaultTimeout(T); p.setDefaultNavigationTimeout(T)
  const watch = (q, who) => {
    q.on('pageerror', e => errors.push([who.now, 'page', String(e).slice(0, 300)]))
    q.on('console', m => { if (m.type() === 'error') errors.push([who.now, 'console', m.text().slice(0, 300)]) })
    q.on('response', r => { if (r.status() >= 500) errors.push([who.now, 'http ' + r.status(), r.url().replace(url, '')]) })
  }
  const who = { now: 'login' }; watch(p, who)
  const open = new Map() // requests under way, by page
  const follow = q => { const m = new Map(); open.set(q, m); q.on('request', r => { m.set(r, Date.now()); m.last = Date.now() }); const end = r => { m.delete(r); m.last = Date.now() }; q.on('requestfinished', end); q.on('requestfailed', end)
    q.on('framenavigated', f => { if (f === q.mainFrame()) m.clear() }) } // what the page before had asked for ends without a word
  follow(p)
  const idle = async (q = p) => { // nothing asked for 1 s, and no answer awaited (but for those of more than a minute: a page left with a request open)
    const m = open.get(q), s = Date.now(); await q.waitForTimeout(300)
    const loading = () => q.evaluate(() => !!document.querySelector('.o_loading_indicator, .o_loading, .fa-spinner')).catch(() => true)
    while (Date.now() - s < T && ([...m.values()].some(t => Date.now() - t < 60000) || Date.now() - (m.last || 0) < 1000 || await loading())) await q.waitForTimeout(100)
    for (const [r, t] of m) if (Date.now() - t >= 60000) { console.log('   no answer after 60 s:', r.method(), r.url().replace(url, '').slice(0, 120)); m.delete(r) }
  }
  const shot = async (n, q = p) => { await q.screenshot({ path: `${out}/${n}.png` }) }
  const step = async (name, f, q = p) => {
    who.now = name; const s = Date.now()
    try { res[name] = await f() } catch (e) { res[name] = 'FAILED: ' + String(e).split('\n')[0].slice(0, 200); await shot('failed-' + name.replace(/\W+/g, '-'), q).catch(() => 0) }
    console.log(at(), name, JSON.stringify(res[name]).slice(0, 200), ((Date.now() - s) / 1000).toFixed(1) + ' s')
  }
  const dialog = async () => { const d = p.locator('.o_error_dialog, .modal .o_error_detail'); return (await d.count()) ? (await d.first().innerText()).slice(0, 300) : null }
  await step('login', async () => {
    await p.goto(url + '/web/login'); await p.fill('#login', 'admin'); await p.fill('#password', 'admin'); await shot('login')
    await p.locator('form.oe_login_form button[type=submit]').click(); await p.waitForSelector('.o_main_navbar'); await idle(); await shot('home'); return p.url().replace(url, '') })
  const menu = async () => { if (!await p.locator('.o_app').first().isVisible().catch(() => false)) await p.locator('.o_navbar_apps_menu button').first().click(); await p.waitForSelector('.o_app') }
  const apps = await p.evaluate(async () => { const r = await fetch('/web/dataset/call_kw/ir.ui.menu/load_menus', { method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', method: 'call', params: { model: 'ir.ui.menu', method: 'load_menus', args: [false], kwargs: {} } }) }); const m = (await r.json()).result
    return m.root.children.map(i => ({ name: m[i].name, xml: m[i].xmlid })) })
  res.applications = apps.map(a => a.name)
  for (const a of apps) await step('app ' + a.name, async () => {
    if (a.name !== 'Discuss' || !p.url().includes('discuss')) { await p.goto(url + '/odoo'); await p.waitForSelector('.o_main_navbar'); await idle() } // from the first page each time: one application cannot spoil the next
    await menu(); await p.locator(`.o_app[data-menu-xmlid="${a.xml}"]`).first().click()
    if (a.name !== 'Discuss') await p.waitForFunction(() => !/discuss|^\/odoo\/?$/.test(location.pathname), null, { timeout: T }).catch(() => 0) // a loaded machine may take seconds before it asks for anything
    await idle()
    const d = await dialog(), n = a.name.replace(/\W+/g, '-'); await shot('app-' + n); const v = await p.evaluate(() => { const k = document.querySelector('.o_action_manager .o_action, .o_action_manager > div'); return { url: location.pathname, title: (document.querySelector('.o_breadcrumb, .o_control_panel_breadcrumbs') || {}).innerText || '',
      view: k ? [...k.classList].filter(x => /^o_\w+$/.test(x)).join(' ') : '', cards: document.querySelectorAll('.o_kanban_record:not(.o_kanban_ghost)').length, lines: document.querySelectorAll('.o_data_row').length } })
    const r = p.locator('.o_data_row td.o_data_cell:not(.o_handle_cell), .o_kanban_record:not(.o_kanban_ghost)').first(); let form = null
    if (await r.count()) { await r.click({ position: { x: 12, y: 8 }, timeout: 20000 }).catch(() => 0); await idle(); form = (await p.locator('.o_form_view').count()) > 0; await shot('app-' + n + '-2') }
    return { ...v, form, error: d || await dialog() } })
  await step('new customer', async () => {
    await p.goto(url + '/odoo/action-contacts.action_contacts/new'); await p.waitForSelector('.o_form_view'); await idle()
    await p.locator('.o_field_widget[name=name] textarea, .o_field_widget[name=name] input').first().fill('Ada Browser'); await p.locator('.o_form_button_save').click(); await idle(); await shot('customer')
    return [await p.locator('.o_form_view .o_field_widget[name=name] textarea, .o_form_view .o_field_widget[name=name] input').first().inputValue(), await dialog()] })
  await step('new quotation', async () => {
    await p.goto(url + '/odoo/sales/new').catch(() => 0); await p.goto(url + '/odoo/action-sale.action_quotations_with_onboarding/new'); await p.waitForSelector('.o_form_view'); await idle()
    const partner = p.locator('.o_field_widget[name=partner_id] input').first(); await partner.click(); await partner.pressSequentially('Ada Browser', { delay: 30 }); await p.locator('.o-autocomplete--dropdown-item', { hasText: 'Ada Browser' }).first().click(); await idle()
    await p.locator('.o_field_x2many_list_row_add a, .o_field_x2many_list_row_add button').first().click(); await idle(); await p.keyboard.type('Cabinet with Doors', { delay: 30 }) // the new line has the focus
    await p.locator('.o-autocomplete--dropdown-item', { hasText: 'Cabinet with Doors' }).first().click(); await idle(); await p.locator('.o_form_button_save').click(); await idle(); await shot('quotation')
    await p.locator('button[name=action_confirm]:visible').first().click(); await idle(); await shot('order')
    return { state: await p.locator('.o_statusbar_status .o_arrow_button_current').innerText(), total: await p.locator('.oe_subtotal_footer').last().innerText().then(t => t.replace(/\s+/g, ' ')).catch(() => '?'), error: await dialog() } })
  // a visitor in the shop
  const v = await (await b.newContext({ viewport: { width: 1400, height: 900 }, locale: 'en-US' })).newPage(); v.setDefaultTimeout(T); v.setDefaultNavigationTimeout(T); watch(v, who); follow(v)
  await step('site', async () => { await v.goto(url + '/'); await idle(v); await shot('site', v); return await v.title() }, v)
  await step('shop', async () => { await v.goto(url + '/shop'); await idle(v); await shot('shop', v); return await v.locator('.oe_product, .o_wsale_product_grid_wrapper').count() }, v)
  await step('cart', async () => { await v.goto(url + '/shop?search=cabinet with doors'); await idle(v); const l = v.locator('a[href*="/shop/"][href*="cabinet-with-doors"]').first(); await v.goto(url + await l.getAttribute('href')); await idle(v)
    await v.locator('.js_product button[name=add_to_cart]').click(); await idle(v)
    const more = v.locator('button.website_sale_product_configurator_continue_button'); if (await more.count()) { await more.click(); await idle(v) } // a product with options asks for them first
    await v.goto(url + '/shop/cart'); await idle(v); await shot('cart', v)
    return [(await v.locator('#cart_products').innerText()).replace(/\s+/g, ' ').slice(0, 160), (await v.locator('tr[name=o_order_total] .oe_currency_value').first().innerText())] }, v)
  fs.writeFileSync(out + '/result.json', JSON.stringify({ steps: res, errors, seconds: at() }, null, 1)); console.log('errors', errors.length); for (const e of errors.slice(0, 40)) console.log('  ', e.join(' | '))
  await b.close()
})().catch(e => { console.log('stopped:', e); process.exit(1) })
