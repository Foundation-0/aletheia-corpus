# Original Idea from Light Yagami https://x.com/LightYagami2435/status/2126033972614595022

# Refutaciones ER en árbol y la propuesta de un parser para UNSAT

Proyecto en Lean 4.19.0. Ejecuta `lake build` desde la raíz. La compilación incluye los ejemplos.

| Módulo | Resultado |
| --- | --- |
| `PEqualNP/Resolution.lean` | Resolución en árbol, factorización y extensiones frescas de la forma z ↔ (p ∧ q). Cada modelo previo admite una extensión. `ER.sound` demuestra que una refutación de la cláusula vacía implica insatisfacibilidad. |
| `PEqualNP/Parsing.lean` | Compresión por descenso bien fundado desde cualquier árbol de refutación, bajo una condición explícita de progreso. Extracción de las dependencias de cada declaración ER y prueba de aciclicidad. Especificación del parser y cota cuadrática condicional para su traza de trabajo. |
| `PEqualNP/Example.lean` | Refutaciones de (x) ∧ (¬x), una directa de tres nodos y otra con una variable de extensión. Lean calcula sus aristas y comprueba la aciclicidad. |

## Convenciones

Interpretamos 3-3-CNF como anchura a lo sumo tres y a lo sumo tres apariciones totales por variable, contando repeticiones de ambas polaridades. El tamaño de entrada cuenta variables declaradas, cláusulas y apariciones de literales. La cota lineal propuesta cuenta nodos de derivación y tres cláusulas por extensión. Una cota lineal en bits o en el total de literales escritos exige otro argumento.

## Obligaciones de la propuesta

1. Especificar las producciones concretas. `Compressor.progress` exige que desde **cada** refutación demasiado grande se pueda aplicar una producción legal que disminuya una medida natural. `Compressor.fromTree` demuestra entonces la existencia de una secuencia finita que alcanza la cota lineal. Esta demostración es existencial. Para construir un compresor hace falta elegir los pasos de manera efectiva.
2. Construir el parser desde la fórmula. El objetivo inicial UNSAT se representa por el tipo de salida de éxito, una refutación de la cláusula vacía. `parses_iff` usa `Complete` para justificar que el fallo del parser sobre una entrada del fragmento descarta UNSAT. La compresión parte de una refutación ya dada y por sí sola no implementa esta búsqueda.
3. Especificar los estados, las restricciones de vecindad y el orden de aplicación. `ordered_acyclic` verifica un orden suministrado. `ER.dependencies_ordered` demuestra que el orden de declaración sirve para las dependencias de una refutación ER. Queda por demostrar que las restricciones del parser reproducen esas dependencias, y que preservan todas las derivaciones necesarias. La clasificación formal de la gramática como levemente sensible al contexto requiere definir la gramática y precisar la clase.
4. Vincular el programa con una traza de coste. `quadratic` demuestra una cota de 4cn² si hay a lo sumo n búsquedas de ciclos de coste ≤ cn, el DFS y la ordenación cuestan ≤ cn cada uno y el resto cuesta ≤ cn². Esto incluye contabilizar los intentos fallidos, la generación de candidatos y la salida del certificado. Se usa coste unitario.
5. Para concluir P = NP habría que demostrar las obligaciones anteriores pertinentes al decisor, precisar la codificación y vincular el fragmento y sus reducciones con definiciones formales de P y NP.

## Búsqueda ejecutable

`PEqualNP/Search.lean` implementa `Search.parse profundidad fórmula`. El objetivo inicial es derivar la cláusula vacía. El resultado es `some r` con un certificado `ER f`, o `none` si se agotan las alternativas a esa profundidad. El parser también acepta fórmulas fuera de 3-3-CNF. Para probarlo con Lean:

```lean
import PEqualNP.Search
open PEqualNP
def p : Lit (Fin 1) := ⟨0, true⟩
#eval (Search.parse 1 [[p], [p.flip]]).isSome  -- true
```

El DFS explora tres producciones elegidas para esta implementación: factorizar dos literales iguales de una cláusula, resolver dos cláusulas en un pivote complementario y declarar una variable fresca para la conjunción de dos literales de una misma cláusula. Cada rama conserva las pruebas de las cláusulas derivadas. Al introducir una extensión, comprueba el grafo de dependencias y reinicia la base de cláusulas desde la fórmula extendida. La ordenación elimina sucesivamente un vértice sin predecesores pendientes y comprueba el rango de todas las aristas. `Search.topo_sound` demuestra la aciclicidad de cada grafo aceptado.

`Search.parse_sound` demuestra que todo éxito implica UNSAT y `Search.parse_on_model` que una fórmula con modelo devuelve `none` a cualquier profundidad. El archivo comprueba por cómputo una cadena de resolución que se agota con profundidad 1 y tiene éxito con profundidad 2. La profundidad limita los pasos por rama; la enumeración de candidatos y la ordenación mediante listas requieren trabajo adicional. La cota cuadrática condicional de `Parsing.lean` sigue pendiente para un parser concreto.
