namespace CuadradosMagicos3x3.Nivel3.Seccion8_59

/-!
# Teorema #1025 de MILO (`cert_F2_6034961`)

Extracto puro, fiel y autocontenido del Teorema `#1025` del Índice Maestro de MILO,
procedente de `FORMAL_N3/CierreM0UnoCuatroSupervivientes_8_59.lean` (línea 449).

Certifica en el núcleo de Lean 4 (sin `Nat.sqrt`, sin `native_decide`, sin `sorry`) que el
filtro de residuos cuadráticos puro `okF2` descarta los `102` valores de la Fórmula 2
`g_j = 83521 + 4 * j^2` (`1 ≤ j ≤ 102`) sobre el superviviente `N_* = 6034961` de la rama
`m_0 = 1` en el sector `17 ∣ m_G` (`k1 = t = 1`, `F = 289`, `F^2 = 83521`).
-/

def esSq16 (x : Nat) : Bool :=
  let r := x % 16; r == 0 || r == 1 || r == 4 || r == 9

def esSq9 (x : Nat) : Bool :=
  let r := x % 9; r == 0 || r == 1 || r == 4 || r == 7

def esSq5 (x : Nat) : Bool :=
  let r := x % 5; r == 0 || r == 1 || r == 4

def esSq7 (x : Nat) : Bool :=
  let r := x % 7; r == 0 || r == 1 || r == 2 || r == 4

def esSq11 (x : Nat) : Bool :=
  let r := x % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9

def esSq13 (x : Nat) : Bool :=
  let r := x % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12

def esSq19 (x : Nat) : Bool :=
  let r := x % 19
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17

def esSq23 (x : Nat) : Bool :=
  let r := x % 23
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 8 || r == 9 || r == 12 ||
  r == 13 || r == 16 || r == 18

def esSq29 (x : Nat) : Bool :=
  let r := x % 29
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 || r == 16 ||
  r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28

def esSq31 (x : Nat) : Bool :=
  let r := x % 31
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 8 || r == 9 || r == 10 ||
  r == 14 || r == 16 || r == 18 || r == 19 || r == 20 || r == 25 || r == 28

def esSq37 (x : Nat) : Bool :=
  let r := x % 37
  r == 0 || r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 ||
  r == 16 || r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 ||
  r == 34 || r == 36

def esPosibleSq (x : Nat) : Bool :=
  esSq16 x && esSq9 x && esSq5 x && esSq7 x && esSq11 x && esSq13 x &&
  esSq19 x && esSq23 x && esSq29 x && esSq31 x && esSq37 x

def allRange (n start : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p start && allRange k (start + 1) p

def okPar (N g : Nat) : Bool :=
  if g % 2 == 0 || g % 17 == 0 then true
  else
    let g2 := g * g
    let target := 289 * N
    if g2 < target then true
    else
      let rhs := g2 - target
      if rhs % 8 != 0 then true
      else
        let k2 := rhs / 8
        if target < k2 then true
        else !(esPosibleSq k2 && esPosibleSq (target - k2))

def okF2 (N : Nat) : Bool :=
  allRange 102 1 (fun j => okPar N (83521 + 4 * j * j))

/-- **Teorema #1025 de MILO (`cert_F2_6034961`):**
Certificado QR puro de cierre de la Fórmula 2 (`g_j = 83521 + 4 * j^2`, `1 ≤ j ≤ 102`)
para el superviviente `N_* = 6034961`. -/
theorem cert_F2_6034961 : okF2 6034961 = true := by decide

#print axioms cert_F2_6034961

end CuadradosMagicos3x3.Nivel3.Seccion8_59
