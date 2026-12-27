# DesalCert-Q findings

At 45% recovery the staged vessel uses at least 4% less electricity per cubic metre than the uniform vessel throughout the feed box. The proof covers a continuous box in a steady seawater reverse osmosis model. Both vessels meet every model limit throughout that box.

## Where the average fails

At 42 g/L, 31°C, 6% pressure exchanger (PX) mixing and 48% recovery, the uniform calculation predicts flux 15 L/(m² h), wall salt below 62 g/L and net drive above 11 bar. It passes all limits.

The coupled model puts lead flux above 33 against a limit of 28. At the last element, wall salt exceeds 83 g/L against a ceiling of 406679/5000. An outlet check would flag salt here. At 38 g/L, 28°C, 4% mixing and 45% recovery, even the simplified outlet check passes while lead flux exceeds 28.

## Disturbance limits

Let t run from 0 to 1 along a straight path from (38, 25, 1/25) to (42, 19, 1/10) in g/L, °C and PX mixing fraction. At 45% recovery the uniform vessel meets all limits from t = 0 through t = 167/256. Its last element exceeds the salt ceiling from t = 5351/8192 onward. The unresolved width divided by the safe endpoint is 7/5344.

The other paths vary one input at a time. The relative widths are 1/758 for salinity, 7/4609 for temperature and 7/6157 for mixing. Warming breaks the lead flux limit. The other two paths cross the tail salt ceiling. The 129 cells cover both sides of all four brackets. No verdict is assigned inside a bracket.

## Equal recovery and lower energy

The 649 shared cells span [361/10, 399/10] g/L, [22, 28]°C and [1/50, 3/50] mixing. The uniform grade is 21/20. Staging uses grade 1 twice, then 9/5 six times, with 2 bar added before element five. Each feed gets its own pressure setting.

Specific energy consumption (SEC) is in kWh/m³ of product. Staged SEC never exceeds 17326001/8388608. Uniform SEC reaches at least 36967759/16777216 at the cold, saline corner. The worst case falls by at least 131371/2097152 of baseline.

The certified saving fraction is at least 265273/4194304 at the centre and 350837/8388608 throughout. Lead flux falls by at least 24052925/8388608 L/(m² h) everywhere. Even the highest staged flux is below 25. The largest uniform upper bound is 2849/8388608 below the limit of 28.

## Necessary work

At the centre the ideal zero-passage reference is at least 2176271/2097152. Including finite flux, polarization, friction and pump losses gives 29119371/16777216. Bounding all intermediate boost schedules raises the SEC floor to 377/200. The staged SEC exceeds this floor by [11968073, 11968323]/209715200.

At (399/10, 22, 3/50) the floor is 1993/1000 and the gap is [68461907, 68463157]/1048576000. Both gaps are below 1/30 of their floor. These bounds allow grades up to 9/5 at 25°C and arbitrary nonnegative intermediate lifts in this eight-element train. The optimum within those bounds remains unknown.

## Scope

The salt ceiling is a temperature-dependent proxy. It cannot establish gypsum precipitation, its rate or field safety. The lumped model ignores permeate osmotic pressure, ageing and transients. Energy covers the listed pumps and PX only. The operating limits and membrane coefficients need site data before use.
