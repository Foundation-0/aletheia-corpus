#pragma once
// Keep elementary subproducts in registers in the primary build. The control
// build leaves the inlining decision up to the compiler at the same -O3.
#if defined(DOOR36_CONTROL) || !defined(__GNUC__)
#define D36_LEAF
#else
#define D36_LEAF [[gnu::always_inline]]
#endif
