# Algoritmo de Kaoru: búsqueda por configuraciones

Implementación experimental de la propuesta de Kaoru Aguilera Katayama:
explorar ambos valores del certificado y compartir continuaciones al llegar a
la misma configuración completa.

## Uso inmediato

Python 3.10 o posterior. El solver no requiere instalar paquetes.

```bash
python kaoru_configuraciones.py test
python kaoru_configuraciones.py demo
python kaoru_configuraciones.py solve ejemplo.cnf --output solucion.json
python kaoru_configuraciones.py solve ejemplo_unsat.cnf
```

`SAT` incluye un certificado que se comprueba contra todas las cláusulas.
`UNSAT` solo aparece tras completar una exploración que rechaza.
`UNKNOWN` indica que se alcanzó un límite de tiempo o de frontera.
El orden de variables del adaptador CNF es el orden numérico del archivo.

```bash
python kaoru_configuraciones.py solve mi_archivo.cnf --max-frontier 200000 --max-seconds 60
```

El límite temporal corresponde a la búsqueda; el preprocesamiento se informa
por separado. Guardar predecesores para recuperar certificados puede ocupar
más memoria que las dos capas usadas en los benchmarks de decisión.

## Repetir las mediciones

```bash
python benchmark.py --out resultados_nuevos --repeats 5
python analizar.py --results resultados_nuevos
```

Para una ejecución abreviada: agrega `--quick` al benchmark.
Solo `analizar.py` necesita `numpy` y `matplotlib`.
El notebook `kaoru_colab.ipynb` contiene el experimento completo en una única
celda de código y es independiente de los archivos vecinos.

## Archivos

- `kaoru_configuraciones.py`: motor genérico, adaptadores DFA y CNF, lector
  DIMACS, recuperación de certificado y comprobaciones independientes.
- `benchmark.py`: 68 casos; cinco repeticiones por caso en la ejecución guardada.
- `analizar.py`: regresiones descriptivas, figura e informe.
- `resultados/mediciones.json`: todas las muestras, semillas y conteos por capa.
- `resultados/resumen.json`: agregaciones y ajustes.
- `resultados/informe.md`: resultados, parámetros, modelos de entrada y alcance.
- `resultados/complejidad.png` y `.svg`: figura exportada.
- `ejemplo.cnf` y `ejemplo_unsat.cnf`: entradas para probar la interfaz.

## Adaptar un verificador

El objeto debe proporcionar `length`, `initial`, `step(position, state, bit)` y
`accept(state)`. `step` consume un bit nuevo y devuelve la siguiente memoria
completa o `None` cuando rechaza. El estado debe ser inmutable y hashable.
La capa ya incluye la posición del certificado. Cualquier otra información
que altere el futuro, como un reloj adicional, debe estar dentro del estado.

```python
from kaoru_configuraciones import explore, make_dfa

verifier = make_dfa(states=128, seed=17)
result = explore(verifier, witness=True)
print(result.outcome, result.configurations)
if result.certificate is not None:
    assert verifier.check_certificate(result.certificate)
```

Los ejemplos DFA cumplen las condiciones de memoria logarítmica y consultas
polilogarítmicas en el modelo de entrada aleatoria declarado. El adaptador SAT
directo retiene los valores de variables que necesitan las cláusulas pendientes;
su memoria depende de la anchura de esa frontera. El paquete no contiene una
implementación del verificador holográfico para SAT. Los exponentes ajustados
describen estas pruebas, no una cota universal para otros verificadores.
