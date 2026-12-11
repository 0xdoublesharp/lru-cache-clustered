// Node16 and Node18 resolution cannot require an ESM declaration directly.
// Keep the constructors and their private fields identical across both formats.
import type * as api from './index.js' with { 'resolution-mode': 'import' };
export type * from './index.js' with { 'resolution-mode': 'import' };
export declare const LRUCacheClustered: typeof api.LRUCacheClustered;
export type LRUCacheClustered<K extends {} = string, V extends {} = {}> = api.LRUCacheClustered<K, V>;
export { LRUCacheClustered as default, LRUCacheClustered as LRUCacheForClustersAsPromised };
export declare const wrap: typeof api.wrap;
export declare const memoize: typeof api.memoize;
