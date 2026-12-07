// What this page runs. The SDK version is the package vendored into lib/ by
// `npm run vendor` (package.json pins it, and the vendor script checks this file
// against the installed package). The weights revision is the one that SDK
// pins for Toxic, from the core's manifest at that release.
export const VERSION = { sdk: "4.3.0", weights: "v0.2.2" };
