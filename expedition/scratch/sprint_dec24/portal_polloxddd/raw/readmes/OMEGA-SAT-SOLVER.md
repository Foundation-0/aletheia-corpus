# OMEGA SAT SOLVER

Dos solvers de SAT en C++17, con celdas independientes para Google Colab, verificación de modelos, pruebas de corrección y comparación reproducible con Kissat.

| Solver | Diseño | Uso principal |
|---|---|---|
| **OMEGA-FAST** | Búsqueda local incremental + CDCL propio limitado + respaldo exacto | Encontrar soluciones rápidamente, con decisión completa si se deja terminar |
| **OMEGA-EXACT** | Simplificación, componentes, 2-SAT, XOR reconocido, eliminación tabular y códigos de cobertura | Decisión determinista con análisis explícito de complejidad |

El código de ambos motores está en este repositorio. Kissat se utiliza como **referencia independiente**, no como dependencia ni como motor oculto. El objetivo de rendimiento se evalúa en [los resultados completos](docs/BENCHMARKS.md); no se presupone superioridad sobre otros solvers.

**Medición publicada:** con 40 instancias sintéticas, tres repeticiones y dos segundos por ejecución, FAST resolvió **37/40**, EXACT **10/40** y Kissat **38/40**. FAST fue entre **42 y 76 veces más rápido** en las tres instancias plantadas de 4,000 variables; Kissat obtuvo el mejor resultado global con penalización por timeout. Los datos completos incluyen todos los casos y los límites agotados.

## Google Colab: una celda por solver

| | Abrir notebook | Copiar la celda completa |
|---|---|---|
| FAST | [Abrir en Colab](https://colab.research.google.com/github/PolloXDDD/OMEGA-SAT-SOLVER/blob/main/colab/OMEGA_FAST.ipynb) | [omega_fast_one_cell.py](colab/omega_fast_one_cell.py) |
| EXACT | [Abrir en Colab](https://colab.research.google.com/github/PolloXDDD/OMEGA-SAT-SOLVER/blob/main/colab/OMEGA_EXACT.ipynb) | [omega_exact_one_cell.py](colab/omega_exact_one_cell.py) |

1. Ejecuta la única celda en un runtime de **CPU**.
2. Sube uno o varios archivos DIMACS `.cnf`.
3. Recibe un `.txt` por archivo, con `SATISFIABLE`, `UNSATISFIABLE` o `UNKNOWN` y, para SAT, la asignación completa.

`TIME_LIMIT = 300.0` establece cinco minutos por instancia; usa `0` para esperar hasta terminar. Un límite agotado produce `UNKNOWN`. Las celdas contienen los fuentes comprimidos y sus hashes SHA-256: no dependen de descargar el repositorio. La compilación se realiza antes de subir el archivo.

## Compilar y ejecutar localmente

```bash
make -j2
./build/omega_fast examples/sat.cnf --out fast_solution.txt --time 300
./build/omega_exact examples/unsat.cnf --out exact_solution.txt --time 300
```

Requisitos: Linux/macOS con `g++` compatible con C++17; Python 3 para pruebas y benchmarks. No se requiere GPU, PySAT ni un solver externo para ejecutar OMEGA. Los fuentes usan el encabezado de GCC `bits/stdc++.h`.

Los códigos de salida siguen la convención SAT: **10 = SAT, 20 = UNSAT, 0 = UNKNOWN, 2 = error**. Por ello, un shell puede marcar una solución correcta como un código distinto de cero. Los archivos incorrectos se rechazan, sin inventar una respuesta SAT/UNSAT.

Ejemplo de solución:

```text
c OMEGA FAST 1.0
s SATISFIABLE
v 1 -2 3 -4 0
```

Un literal positivo indica verdadero; uno negativo, falso. Todos los modelos se verifican contra las cláusulas originales antes de emitirse. `UNSATISFIABLE` es la conclusión del algoritmo completo; esta versión no exporta una prueba DRAT/LRAT independiente.

## Complejidad que realmente implementa

Sea `n` el número de variables activas y `k` el máximo tamaño de cláusula, después de las simplificaciones, y `N` el número de variables declaradas. El coste polinomial incluye la salida completa de `N` valores. Para **k fijo**, la ruta de cobertura de OMEGA-EXACT tiene cota

\[
\operatorname{poly}(|F|+N)\left(\frac{2k}{k+1}\right)^{n+o(n)}.
\]

Para **3-SAT** es `poly(|F|+N) · 1.5^(n+o(n))`, con espacio polinomial en el modelo asintótico. El término `o(n)` no se omite ni se presenta como una constante pequeña. Esta es una adaptación ejecutable de técnicas conocidas de cobertura; **no es el mejor exponente teórico publicado para 3-SAT**, ni una cota polinomial.

En CNF de anchura arbitraria se conserva la alternativa de enumeración y una cota `O*(2^n)`. En componentes que admiten la eliminación dentro de los límites configurados, el coste es `O*(2^w)`, donde `w` es la anchura **del orden calculado**, no la anchura óptima. Los componentes independientes se resuelven por separado: sus costes se suman.

OMEGA-FAST hereda la misma cota de peor caso con sus presupuestos predeterminados: realiza como máximo 300,000 flips y 100,000 conflictos antes del respaldo exacto. La aleatoriedad decide el orden de búsqueda, no la validez de una respuesta. El modo de diagnóstico `--cdcl-only` no tiene este límite de conflictos ni esta garantía de exponente.

La derivación completa y sus condiciones están en [COMPLEXITY.md](docs/COMPLEXITY.md) y en el [paper](paper/omega_sat.pdf).

## Opciones

| Opción | Predeterminado | Efecto |
|---|---:|---|
| `--time S` | `0` | Límite de tiempo cooperativo; 0 = ilimitado |
| `--out archivo.txt` | stdout | Archivo de resultado |
| `--seed N` | `1` | Semilla del motor heurístico |
| `--flips N` | `300000` | Presupuesto de búsqueda local; 0 la omite |
| `--conflicts N` | `100000` | Presupuesto CDCL antes del respaldo; N > 0 |
| `--sls-only` | desactivado | Solo búsqueda local; puede devolver UNKNOWN |
| `--cdcl-only` | desactivado | CDCL completo sin prefijo local ni respaldo |
| `--dp-width W` | `18` | Anchura máxima tabular; rango -1 a 24 |
| `--no-dp` | desactivado | Omite eliminación tabular, mantiene 2-SAT |
| `--cover-only` | desactivado | Fuerza cobertura después de simplificar y separar componentes |

Las opciones de búsqueda local/CDCL corresponden a FAST. Las de eliminación/cobertura controlan EXACT y el respaldo de FAST. El presupuesto tabular adicional limita la suma de filas previstas a `2^27`.

## Pruebas y reproducción

```bash
make test
python3 scripts/test_colab.py
bash scripts/build_kissat.sh
python3 tests/test_solvers.py --kissat build/kissat-baseline/build/kissat
python3 benchmarks/run.py --kissat build/kissat-baseline/build/kissat --timeout 2 --repeats 3
python3 benchmarks/report.py
```

Las pruebas incluyen fuerza bruta independiente, todas las 256 fórmulas formadas por subconjuntos de las ocho cláusulas no vacías sobre dos variables, fórmulas aleatorias, modelos completos, entradas malformadas, límites de tiempo, rutas forzadas, cobertura exhaustiva de bloques y reversibilidad del estado incremental. GitHub Actions ejecuta estas pruebas y UBSan.

## Paper y mapa del código

- [Paper en inglés, PDF](paper/omega_sat.pdf) · [Fuente LaTeX](paper/omega_sat.tex).
- [Arquitectura e invariantes](docs/ARCHITECTURE.md).
- [Resultados, protocolo y límites del benchmark](docs/BENCHMARKS.md).
- [Datos crudos y entorno](benchmarks/results/).
- [Motor heurístico y CDCL](src/fast.cpp), [motor exacto](src/exact_engine.hpp), [lector DIMACS y estado incremental](src/common.hpp).
- [Referencias y atribución](docs/REFERENCES.md).

Para regenerar las celdas después de modificar C++: `python3 scripts/make_colab.py`. Para recompilar el paper: `make paper`.

Proyecto de Kaoru Aguilera Katayama, desarrollado con asistencia de OpenAI Codex. Licencia MIT para el código original. Las técnicas y sus autores se atribuyen en el paper y en las referencias.
