import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Teorema1025CertF26034961

namespace CuadradosMagicos3x3.Nivel3.Seccion8_59

/-!
# Verificación estructural y motores del Teorema #1025 de MILO (`cert_F2_6034961`)

Contiene cuatro motores independientes y el Teorema Maestro:
1. `motor1_sonido_qr_y_allRange_1025`: corrección de `esPosibleSq (x * x) = true`, de `allRange`
   y extracción puntual `okPar 6034961 (83521 + 4 * j * j) = true` para `1 ≤ j ≤ 102`.
2. `motor2_puente_exclusion_F2_6034961_1025`: puente diofántico que traduce `cert_F2_6034961` en
   la inexistencia de soluciones enteras `(K1, L1, g)` con `|g| = 83521 + 4 * j^2` (`1 ≤ j ≤ 102`),
   `17 ∤ g`, `K1^2 + L1^2 = 289 * 6034961` y `9 * K1^2 + L1^2 = g^2`.
3. `motor3_obstruccion_universal_mod128_1025`: demostración algebraica universal e incondicional
   módulo `128` que descarta `K1^2 + L1^2 = 289 * 6034961 ∧ 9 * K1^2 + L1^2 = (83521 + 4 * j^2)^2`
   para **todo** entero `j : ℤ` (sin cota superior sobre `j` ni hipótesis `17 ∤ g`).
4. `motor4_necesidad_hipotesis_y_contraste_1025`: necesidad estricta de la hipótesis `¬ (17 : ℤ) ∣ g`
   en el puente `okPar` (testigo exacto `N = 1, g = 17, K1 = 0, L1 = 17`), imparidad universal de
   `g_j`, cotas extremas `g_1 = 83525`, `g_102 = 125137` y factorización `6034961 = 593 * 10177`.
5. `teorema_1025_maestro_cert_F2_6034961`: conjunción maestra de `#1025` y los cuatro motores.
-/

private lemma esSq_sq_mod (m : Nat) (f : Nat → Bool)
    (h : ∀ r : Fin m, f ((r.val * r.val) % m) = true)
    (hmod : ∀ x : Nat, f x = f (x % m)) (hm : 0 < m) (x : Nat) :
    f (x * x) = true := by
  rw [hmod (x * x), Nat.mul_mod]
  have hlt : x % m < m := Nat.mod_lt x hm
  simpa using h ⟨x % m, hlt⟩

private lemma esPosibleSq_of_sq (x : Nat) : esPosibleSq (x * x) = true := by
  have h16 : esSq16 (x * x) = true := esSq_sq_mod 16 esSq16 (by decide) (fun n => by simp [esSq16]) (by decide) x
  have h9 : esSq9 (x * x) = true := esSq_sq_mod 9 esSq9 (by decide) (fun n => by simp [esSq9]) (by decide) x
  have h5 : esSq5 (x * x) = true := esSq_sq_mod 5 esSq5 (by decide) (fun n => by simp [esSq5]) (by decide) x
  have h7 : esSq7 (x * x) = true := esSq_sq_mod 7 esSq7 (by decide) (fun n => by simp [esSq7]) (by decide) x
  have h11 : esSq11 (x * x) = true := esSq_sq_mod 11 esSq11 (by decide) (fun n => by simp [esSq11]) (by decide) x
  have h13 : esSq13 (x * x) = true := esSq_sq_mod 13 esSq13 (by decide) (fun n => by simp [esSq13]) (by decide) x
  have h19 : esSq19 (x * x) = true := esSq_sq_mod 19 esSq19 (by decide) (fun n => by simp [esSq19]) (by decide) x
  have h23 : esSq23 (x * x) = true := esSq_sq_mod 23 esSq23 (by decide) (fun n => by simp [esSq23]) (by decide) x
  have h29 : esSq29 (x * x) = true := esSq_sq_mod 29 esSq29 (by decide) (fun n => by simp [esSq29]) (by decide) x
  have h31 : esSq31 (x * x) = true := esSq_sq_mod 31 esSq31 (by decide) (fun n => by simp [esSq31]) (by decide) x
  have h37 : esSq37 (x * x) = true := esSq_sq_mod 37 esSq37 (by decide) (fun n => by simp [esSq37]) (by decide) x
  simp [esPosibleSq, h16, h9, h5, h7, h11, h13, h19, h23, h29, h31, h37]

private lemma allRange_sound (n start : Nat) (p : Nat → Bool)
    (h : allRange n start p = true) :
    ∀ x, start ≤ x → x < start + n → p x = true := by
  induction n generalizing start with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro x h1 h2
    by_cases heq : x = start
    · subst heq; exact h.1
    · exact ih (start + 1) h.2 x (by omega) (by omega)

/-- **Motor 1:** Corrección del filtro QR `esPosibleSq` sobre cuadrados naturales y extracción
de `okPar 6034961 (83521 + 4 * j * j) = true` para todo `1 ≤ j ≤ 102`. -/
theorem motor1_sonido_qr_y_allRange_1025 :
    (∀ x : Nat, esPosibleSq (x * x) = true) ∧
    (∀ j : Nat, 1 ≤ j → j ≤ 102 → okPar 6034961 (83521 + 4 * j * j) = true) := by
  refine ⟨esPosibleSq_of_sq, ?_⟩
  intro j hj1 hj2
  exact allRange_sound 102 1 (fun k => okPar 6034961 (83521 + 4 * k * k)) cert_F2_6034961 j hj1 (by omega)

private lemma contra_de_okPar (N : Nat) (g K1 L1 : ℤ)
    (hg_odd : g.natAbs % 2 = 1) (hg17 : ¬ (17 : ℤ) ∣ g)
    (h1 : K1 ^ 2 + L1 ^ 2 = 289 * (N : ℤ))
    (h2 : 9 * K1 ^ 2 + L1 ^ 2 = g ^ 2)
    (hok : okPar N g.natAbs = true) : False := by
  set gN := g.natAbs
  set kN := K1.natAbs
  set lN := L1.natAbs
  have hg17N : gN % 17 ≠ 0 := fun h => hg17 (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  have h1N : kN * kN + lN * lN = 289 * N := by
    have hZ : (kN : ℤ) * kN + (lN : ℤ) * lN = 289 * (N : ℤ) := by
      have hk : (kN : ℤ) * kN = K1 ^ 2 := by simpa [kN, sq] using Int.natAbs_sq K1
      have hl : (lN : ℤ) * lN = L1 ^ 2 := by simpa [lN, sq] using Int.natAbs_sq L1
      rw [hk, hl]; exact h1
    exact_mod_cast hZ
  have h2N : 9 * (kN * kN) + lN * lN = gN * gN := by
    have hZ : 9 * ((kN : ℤ) * kN) + (lN : ℤ) * lN = (gN : ℤ) * gN := by
      have hk : (kN : ℤ) * kN = K1 ^ 2 := by simpa [kN, sq] using Int.natAbs_sq K1
      have hl : (lN : ℤ) * lN = L1 ^ 2 := by simpa [lN, sq] using Int.natAbs_sq L1
      have hg : (gN : ℤ) * gN = g ^ 2 := by simpa [gN, sq] using Int.natAbs_sq g
      rw [hk, hl, hg]; exact h2
    exact_mod_cast hZ
  have hge : 289 * N ≤ gN * gN := by omega
  have hrhs : gN * gN - 289 * N = 8 * (kN * kN) := by omega
  have hmod8 : (gN * gN - 289 * N) % 8 = 0 := by rw [hrhs]; omega
  have hdiv8 : (gN * gN - 289 * N) / 8 = kN * kN := by rw [hrhs]; omega
  have hk_le : kN * kN ≤ 289 * N := by omega
  have hl_eq : 289 * N - kN * kN = lN * lN := by omega
  have hsqK : esPosibleSq (kN * kN) = true := esPosibleSq_of_sq kN
  have hsqL : esPosibleSq (lN * lN) = true := esPosibleSq_of_sq lN
  unfold okPar at hok
  have hcond1 : (gN % 2 == 0 || gN % 17 == 0) = false := by
    simp [hg_odd, hg17N]
  have hcond2 : ¬ gN * gN < 289 * N := by omega
  have hcond3 : ((gN * gN - 289 * N) % 8 != 0) = false := by simp [hmod8]
  have hcond4 : ¬ 289 * N < kN * kN := by omega
  simp only [hcond1, hcond2, hcond3, hdiv8, hcond4, hl_eq, hsqK, hsqL, Bool.false_eq_true,
    ↓reduceIte, Bool.and_self, Bool.not_true] at hok

/-- **Motor 2 (Puente diofántico de `#1025`):**
A partir de `cert_F2_6034961`, no existen enteros `K1, L1, g` ni índice `1 ≤ j ≤ 102`
con `g.natAbs = 83521 + 4 * j^2`, `17 ∤ g`, `K1^2 + L1^2 = 289 * 6034961` y
`9 * K1^2 + L1^2 = g^2`. -/
theorem motor2_puente_exclusion_F2_6034961_1025 :
    ∀ (j : Nat) (g K1 L1 : ℤ),
      1 ≤ j → j ≤ 102 →
      g.natAbs = 83521 + 4 * j * j →
      ¬ (17 : ℤ) ∣ g →
      K1 ^ 2 + L1 ^ 2 = 289 * (6034961 : ℤ) →
      9 * K1 ^ 2 + L1 ^ 2 = g ^ 2 →
      False := by
  intro j g K1 L1 hj1 hj2 hgj hg17 h1 h2
  have hodd : g.natAbs % 2 = 1 := by
    have h2j : 83521 + 4 * j * j = 83521 + 2 * (2 * j * j) := by ring
    omega
  have hok : okPar 6034961 g.natAbs = true := by
    rw [hgj]
    exact motor1_sonido_qr_y_allRange_1025.2 j hj1 hj2
  exact contra_de_okPar 6034961 g K1 L1 hodd hg17 h1 h2 hok

private lemma sq_mod16_cases (k : ℤ) :
    (k ^ 2) % 16 = 0 ∨ (k ^ 2) % 16 = 1 ∨ (k ^ 2) % 16 = 4 ∨ (k ^ 2) % 16 = 9 := by
  set q := k / 16
  set r := k % 16
  have hq : k = 16 * q + r := by omega
  have hr0 : 0 ≤ r := by omega
  have hr1 : r < 16 := by omega
  have hsq : k ^ 2 % 16 = (r * r) % 16 := by
    have h1 : k ^ 2 = r * r + 16 * (q * (16 * q + 2 * r)) := by
      rw [hq]; ring
    rw [h1, Int.add_mul_emod_self_left]
  rw [hsq]
  interval_cases r <;> omega

private lemma f2_rhs_mod128 (j : ℤ) :
    ((83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 = 40 ∨
    ((83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 = 80 ∨
    ((83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 = 104 ∨
    ((83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 = 112 := by
  set q := j / 8
  set r := j % 8
  have hq : j = 8 * q + r := by omega
  have hr0 : 0 ≤ r := by omega
  have hr1 : r < 8 := by omega
  have hmod : ((83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 =
      ((83521 + 4 * r ^ 2) ^ 2 - 289 * (6034961 : ℤ)) % 128 := by
    have h1 : (83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ) =
        ((83521 + 4 * r ^ 2) ^ 2 - 289 * (6034961 : ℤ)) +
        128 * (q * (4 * q + r) * (83521 + 4 * r ^ 2 + 32 * q * (4 * q + r))) := by
      rw [hq]; ring
    rw [h1, Int.add_mul_emod_self_left]
  rw [hmod]
  interval_cases r <;> omega

/-- **Motor 3 (Obstrucción 2-ádica universal módulo 128):**
Para **todo** entero `j : ℤ` (sin acotar `j` ni exigir `17 ∤ g`), el sistema
`K1^2 + L1^2 = 289 * 6034961` y `9 * K1^2 + L1^2 = (83521 + 4 * j^2)^2` es imposible
porque fuerza `(K1^2) % 16 ∈ {5, 10, 13, 14}`, disjunto de `{0, 1, 4, 9}`. -/
theorem motor3_obstruccion_universal_mod128_1025 :
    ∀ (j K1 L1 : ℤ),
      K1 ^ 2 + L1 ^ 2 = 289 * (6034961 : ℤ) →
      9 * K1 ^ 2 + L1 ^ 2 = (83521 + 4 * j ^ 2) ^ 2 →
      False := by
  intro j K1 L1 h1 h2
  have h8 : 8 * K1 ^ 2 = (83521 + 4 * j ^ 2) ^ 2 - 289 * (6034961 : ℤ) := by
    linarith
  have hmod128 := f2_rhs_mod128 j
  rw [← h8] at hmod128
  have hsq := sq_mod16_cases K1
  omega

/-- **Motor 4 (Necesidad de hipótesis y estructura aritmética):**
1. La hipótesis `¬ (17 : ℤ) ∣ g` es necesaria en `contra_de_okPar`: para `N = 1, g = 17, K1 = 0, L1 = 17`
   el sistema tiene solución entera y sin embargo `okPar 1 17 = true`.
2. Todo término `g_j = 83521 + 4 * j^2` es impar; los extremos de Fórmula 2 son `g_1 = 83525` y
   `g_102 = 125137`.
3. `6034961 = 593 * 10177` con ambos factores `≡ 1 (mod 8)`, y `289 * 6034961 = 1744103729 ≡ 49 (mod 128)`. -/
theorem motor4_necesidad_hipotesis_y_contraste_1025 :
    (okPar 1 17 = true ∧ (0 : ℤ) ^ 2 + (17 : ℤ) ^ 2 = 289 * (1 : ℤ) ∧
      9 * (0 : ℤ) ^ 2 + (17 : ℤ) ^ 2 = (17 : ℤ) ^ 2) ∧
    (∀ j : Nat, (83521 + 4 * j * j) % 2 = 1) ∧
    (83521 + 4 * 1 * 1 = 83525 ∧ 83521 + 4 * 102 * 102 = 125137) ∧
    (6034961 = 593 * 10177 ∧ 593 % 8 = 1 ∧ 10177 % 8 = 1 ∧
      289 * 6034961 = 1744103729 ∧ 1744103729 % 128 = 49) := by
  refine ⟨⟨by decide, by norm_num, by norm_num⟩, ?_, by norm_num, by norm_num⟩
  intro j
  have h2j : 83521 + 4 * j * j = 83521 + 2 * (2 * j * j) := by ring
  omega

/-- **Teorema Maestro del Teorema #1025 de MILO (`cert_F2_6034961`):**
Reúne el certificado QR puro `#1025` junto con sus cuatro motores estructurales. -/
theorem teorema_1025_maestro_cert_F2_6034961 :
    okF2 6034961 = true ∧
    (∀ x : Nat, esPosibleSq (x * x) = true) ∧
    (∀ (j : Nat) (g K1 L1 : ℤ),
      1 ≤ j → j ≤ 102 →
      g.natAbs = 83521 + 4 * j * j →
      ¬ (17 : ℤ) ∣ g →
      K1 ^ 2 + L1 ^ 2 = 289 * (6034961 : ℤ) →
      9 * K1 ^ 2 + L1 ^ 2 = g ^ 2 →
      False) ∧
    (∀ (j K1 L1 : ℤ),
      K1 ^ 2 + L1 ^ 2 = 289 * (6034961 : ℤ) →
      9 * K1 ^ 2 + L1 ^ 2 = (83521 + 4 * j ^ 2) ^ 2 →
      False) ∧
    (okPar 1 17 = true ∧ (0 : ℤ) ^ 2 + (17 : ℤ) ^ 2 = 289 * (1 : ℤ) ∧
      9 * (0 : ℤ) ^ 2 + (17 : ℤ) ^ 2 = (17 : ℤ) ^ 2) :=
  ⟨cert_F2_6034961,
   motor1_sonido_qr_y_allRange_1025.1,
   motor2_puente_exclusion_F2_6034961_1025,
   motor3_obstruccion_universal_mod128_1025,
   motor4_necesidad_hipotesis_y_contraste_1025.1⟩

#print axioms cert_F2_6034961
#print axioms motor1_sonido_qr_y_allRange_1025
#print axioms motor2_puente_exclusion_F2_6034961_1025
#print axioms motor3_obstruccion_universal_mod128_1025
#print axioms motor4_necesidad_hipotesis_y_contraste_1025
#print axioms teorema_1025_maestro_cert_F2_6034961

end CuadradosMagicos3x3.Nivel3.Seccion8_59
