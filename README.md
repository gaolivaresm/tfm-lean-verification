# Verificación formal del planteamiento matemático (Lean 4)

Formalización en **Lean 4** (`Mathlib`) de propiedades algebraicas, variacionales y de verosimilitud del Trabajo Final de Magíster:

> *Reconstrucción del campo de material particulado en Quintero-Puchuncaví a partir de una red escasa de estaciones y un modelo de transporte acoplado a WRF* (Guillermo A. Olivares, IMA-PUCV, 2026).

## Estado

`lake build` termina sin errores con Lean 4.30.0 y Mathlib `v4.30.0`. Ningún archivo contiene `sorry`. Los ocho teoremas dependen sólo de los axiomas estándar `propext`, `Classical.choice` y `Quot.sound`; se comprueba con `lake env lean Axiomas.lean`. Quedan advertencias del linter por variables de sección no usadas, que no afectan a los enunciados.

## Qué se demuestra y bajo qué hipótesis

Lo que Lean verifica es el paso algebraico de cada resultado. Las hipótesis que en el TFM son el contenido físico o numérico entran aquí **como supuestos**.

| Teorema | Referencia en el TFM | Qué demuestra | Qué toma como hipótesis |
| :--- | :--- | :--- | :--- |
| `prop_4_4_linear` | Prop. 4.4 (1), ec. (12) | Φ es lineal en el borde g. | Nada adicional. |
| `prop_4_4_row_sum` | Prop. 4.4 (2), Supuesto 4.3 | Φ 1 = 1: las filas suman uno. | A_ff invertible; Π1 = 1; E1 = 1; **A_ff 1 + A_fb 1 = 0**. Esta última es la parte sustantiva del TFM, que la constante resuelve el sistema SUPG, y aquí no se deriva. |
| `prop_4_5_nonneg` | Prop. 4.5 | Φ ≥ 0 entrada a entrada. | **A_ff⁻¹ ≥ 0** directamente, que es la consecuencia de ser M-matriz; no se demuestra que A_ff lo sea. En los datos del TFM la hipótesis no se cumple (tabla 3). |
| `prop_4_5_bounds` | Prop. 4.5 | Cada predicción queda entre el mínimo y el máximo del borde. | Φ ≥ 0 y filas que suman uno. |
| `hessian_pos_def` | Sec. 5.1, ap. A.1, ec. (13) y (19) | La forma cuadrática del Hessiano de J es definida positiva para α, β > 0, aunque haya tramos no observables. De ahí la unicidad del mínimo. | α > 0, β > 0. Las estaciones ausentes se representan con una máscara por marco. |
| `kalman_rts_eq_normal_equations` | Sec. 5.2, ap. A.1, ec. (14) y (19) | Con **K = 2 marcos** y en **forma de información**, el filtro más el paso RTS resuelve las ecuaciones normales de J. | Matriz de Schur invertible. No cubre K marcos generales ni la forma de covarianza de la función `filtro` del código. |
| `hasDerivAt_negTwoLogLik` | Ap. A.2, ec. (20) | Derivada de −2 log L(c) en la forma reducida. | Parte de la forma reducida de (20); no la deriva desde el modelo. |
| `mle_scale_iff_nis_one` | Ap. A.2 | En c > 0, el punto estacionario equivale a Σ dᵀS̃⁻¹d / c = Σ m_k (NIS medio igual a 1). | Sólo la condición de punto estacionario; no demuestra que sea un mínimo. |

## Compilación

Con elan (instalación estándar):

```bash
lake exe cache get
lake build
lake env lean Axiomas.lean
```

Sin elan, con Lean de Spack (`spack install lean4@4.30.0`) en el `PATH`: la caché de Mathlib no sirve, porque el compilador tiene otro hash, y `lake build` compila desde la fuente las partes de Mathlib que se importan. En una máquina de 12 núcleos tomó del orden de una hora; la versión oficial con `cache get` tarda minutos.
