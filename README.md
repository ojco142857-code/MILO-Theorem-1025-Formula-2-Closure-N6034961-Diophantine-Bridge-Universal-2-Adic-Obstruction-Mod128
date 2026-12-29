# Teorema #1025 de MILO (`cert_F2_6034961`)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Fuente en MILO / MILO Source:** `FORMAL_N3/CierreM0UnoCuatroSupervivientes_8_59.lean` (Sección 8.59, línea 449)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar)

---

## Español

### Descripción científica

El **Teorema #1025 de MILO** (`CuadradosMagicos3x3.Nivel3.Seccion8_59.cert_F2_6034961`) certifica en el núcleo de Lean 4, con **0 axiomas**, que el filtro de residuos cuadráticos puro `okF2` (sin `Nat.sqrt`, sobre los 11 módulos $\{16, 9, 5, 7, 11, 13, 19, 23, 29, 31, 37\}$) descarta los `102` valores $g_j = 83\,521 + 4j^2$ ($1 \le j \le 102$) de la **Fórmula 2** sobre el superviviente $N_* = 6\,034\,961 = 593 \times 10\,177$ en la rama $m_0 = 1$ del sector $17 \mid m_G$ ($k_1 = t = 1$, $F = 289$, $F^2 = 83\,521$).

Además del extracto puro, el módulo de verificación formaliza cuatro motores independientes y el Teorema Maestro:
1. **Motor 1 (`motor1_sonido_qr_y_allRange_1025`):** corrección de `esPosibleSq (x * x) = true` y de `allRange`, deduciendo `okPar 6034961 (83521 + 4 * j * j) = true` para todo $1 \le j \le 102$.
2. **Motor 2 (`motor2_puente_exclusion_F2_6034961_1025`):** puente diofántico que traduce `#1025` en la inexistencia de enteros $(K_1, L_1, g)$ con $|g| = 83\,521 + 4j^2$ ($1 \le j \le 102$), $17 \nmid g$, $K_1^2 + L_1^2 = 289 \cdot 6\,034\,961$ y $9 K_1^2 + L_1^2 = g^2$.
3. **Motor 3 (`motor3_obstruccion_universal_mod128_1025`):** demostración algebraica universal módulo $128$ que excluye el sistema para **todo** $j \in \mathbb{Z}$ (sin cota superior ni condición $17 \nmid g$), al probar que $K_1^2 \bmod 16 \in \{5, 10, 13, 14\}$, disjunto de $\{0, 1, 4, 9\}$.
4. **Motor 4 (`motor4_necesidad_hipotesis_y_contraste_1025`):** testigo exacto ($N = 1, g = 17, K_1 = 0, L_1 = 17$) que prueba la necesidad estricta de $17 \nmid g$ en `contra_de_okPar`, imparidad universal de $g_j$, extremos $g_1 = 83\,525$, $g_{102} = 125\,137$ y factorización $6\,034\,961 = 593 \times 10\,177$ ($593 \equiv 10\,177 \equiv 1 \pmod 8$).

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente la Fórmula 2 para $N_* = 6\,034\,961$ en la rama $m_0 = 1$ del sector $17 \mid m_G$ ($k_1 = t = 1$). No constituye el cierre global del nivel $N_3$ ni del problema $9/9$ con $\omega(E) \ge 4$.

---

## English

### Scientific Description

**MILO Theorem #1025** (`CuadradosMagicos3x3.Nivel3.Seccion8_59.cert_F2_6034961`) certifies inside the Lean 4 kernel, with **0 axioms**, that the pure quadratic-residue filter `okF2` (without `Nat.sqrt`, over the 11 moduli $\{16, 9, 5, 7, 11, 13, 19, 23, 29, 31, 37\}$) rules out all `102` values $g_j = 83\,521 + 4j^2$ ($1 \le j \le 102$) of **Formula 2** for the surviving candidate $N_* = 6\,034\,961 = 593 \times 10\,177$ in the $m_0 = 1$ branch of the $17 \mid m_G$ sector ($k_1 = t = 1$, $F = 289$, $F^2 = 83\,521$).

Alongside the pure extract, the verified module formalizes four structural engines and a Master Theorem:
1. **Engine 1 (`motor1_sonido_qr_y_allRange_1025`):** soundness of `esPosibleSq (x * x) = true` and `allRange`.
2. **Engine 2 (`motor2_puente_exclusion_F2_6034961_1025`):** Diophantine bridge proving the nonexistence of integers $(K_1, L_1, g)$ with $|g| = 83\,521 + 4j^2$ ($1 \le j \le 102$), $17 \nmid g$, $K_1^2 + L_1^2 = 289 \cdot 6\,034\,961$, and $9 K_1^2 + L_1^2 = g^2$.
3. **Engine 3 (`motor3_obstruccion_universal_mod128_1025`):** universal 2-adic obstruction modulo $128$ ruling out the system for **all** $j \in \mathbb{Z}$ (without bounding $j$ or assuming $17 \nmid g$), since $K_1^2 \bmod 16 \in \{5, 10, 13, 14\} \cap \{0, 1, 4, 9\} = \emptyset$.
4. **Engine 4 (`motor4_necesidad_hipotesis_y_contraste_1025`):** necessity witness ($N = 1, g = 17, K_1 = 0, L_1 = 17$) for $17 \nmid g$, universal oddness of $g_j$, endpoints $g_1 = 83\,525$, $g_{102} = 125\,137$, and factorization $6\,034\,961 = 593 \times 10\,177$.

### Honest Scope Delimitation

This package unconditionally closes Formula 2 for $N_* = 6\,034\,961$ in the $m_0 = 1$ branch of the $17 \mid m_G$ sector ($k_1 = t = 1$). It does not close the full $N_3$ level or the general $9/9$ magic square of squares problem with $\omega(E) \ge 4$.

---

## Contenido del paquete / Package Contents (12 archivos / files)

1. `Articulo_Cientifico_Teorema_1025.pdf`
2. `Articulo_Cientifico_Teorema_1025.tex`
3. `Demostracion_Completa_Teorema_1025.pdf`
4. `Demostracion_Completa_Teorema_1025.tex`
5. `README.md`
6. `Teorema1025CertF26034961.lean`
7. `Teorema1025CertF26034961Verificado.lean`
8. `VERIFICACION_FINAL_LEAN.txt`
9. `verificacion_lean_registro.txt`
10. `lakefile.lean`
11. `lake-manifest.json`
12. `lean-toolchain`
