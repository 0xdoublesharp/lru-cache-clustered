// Compile against the built package through both export conditions. A copied
// class declaration in index.d.cts would give the cache a second private identity.
import cjs = require('@0xdoublesharp/lru-cache-clustered');

async function checkExports() {
  const esm = await import('@0xdoublesharp/lru-cache-clustered');
  const typed: cjs.LRUCacheClustered<string, number> = new cjs.default<string, number>();
  const alias: cjs.LRUCacheForClustersAsPromised<string, number> = typed;
  const memoized: (key: string) => Promise<number> = cjs.memoize(
    alias,
    (key: string) => Number(key),
    (key) => key,
  );
  const raw = new cjs.LRUCacheClustered<string, string>();
  const codec = { encode: (value: number) => String(value), decode: (value: string) => Number(value) };
  const wrapped = cjs.wrap(raw, codec);
  const legacy: cjs.WrappedCache<string, number> = wrapped;
  const encoded: string | undefined = await wrapped.cache.get('key');
  const decoded: number | undefined = await esm.wrap(raw, codec).get('key');
  return { legacy, encoded, decoded, memoized };
}

void checkExports;
