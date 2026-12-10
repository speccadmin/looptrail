/* Loop Trail offline support. App files: network first (so updates arrive),
   the saved copy when offline or slow. Fonts: saved copy first. */
const CACHE = 'looptrail-v2';
const FILES = ['./', 'index.html', 'engine.js', 'manifest.json', 'icons/heart-180.png', 'icons/heart-192.png', 'icons/heart-512.png'];
// must match the stylesheet link in index.html exactly
const FONT_CSS = 'https://fonts.googleapis.com/css2?family=Barlow+Condensed:wght@600;700&family=Barlow:wght@400;500;600&display=swap';
const FONT_HOSTS = ['fonts.googleapis.com', 'fonts.gstatic.com'];

// fetch the font stylesheet and every font file it names, so the first launch
// already has them for offline use
async function cacheFonts(c) {
  const res = await fetch(FONT_CSS);
  if (!res.ok) return;
  const css = await res.clone().text();
  await c.put(FONT_CSS, res);
  const urls = [...css.matchAll(/url\((https:[^)]+)\)/g)].map(m => m[1]);
  await Promise.all(urls.map(u => fetch(u).then(r => (r.ok ? c.put(u, r) : null)).catch(() => null)));
}

self.addEventListener('install', e => {
  e.waitUntil(caches.open(CACHE)
    .then(c => c.addAll(FILES).then(() => cacheFonts(c).catch(() => null)))
    .then(() => self.skipWaiting()));
});

self.addEventListener('activate', e => {
  e.waitUntil(caches.keys()
    .then(keys => Promise.all(keys.filter(k => k !== CACHE).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});

function cacheFirst(req) {
  return caches.open(CACHE).then(c => c.match(req).then(hit => hit || fetch(req).then(res => {
    c.put(req, res.clone());
    return res;
  })));
}

function networkFirst(req) {
  return new Promise(resolve => {
    let done = false;
    const finish = r => { if (!done && r) { done = true; resolve(r); } };
    const saved = () => caches.match(req, { ignoreSearch: true });
    const slow = setTimeout(() => saved().then(finish), 2500);
    fetch(req).then(res => {
      clearTimeout(slow);
      if (res.ok) { const copy = res.clone(); caches.open(CACHE).then(c => c.put(req, copy)); }
      finish(res);
    }, () => {
      clearTimeout(slow);
      saved().then(r => finish(r || Response.error()));
    });
  });
}

self.addEventListener('fetch', e => {
  const req = e.request;
  if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (FONT_HOSTS.includes(url.hostname)) e.respondWith(cacheFirst(req));
  else if (url.origin === location.origin) e.respondWith(networkFirst(req));
});
