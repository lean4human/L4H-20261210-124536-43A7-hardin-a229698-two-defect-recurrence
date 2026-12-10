import Mathlib

abbrev hardinA229698Row (q k : ℕ) := Fin k → Fin q

/-- Count equal-colour bonds for the specified row pairs. -/
def hardinA229698BondDefects {q k : ℕ}
    (bonds : Finset (Fin k × Fin k)) (left right : hardinA229698Row q k) : ℕ :=
  (bonds.filter fun e => left e.1 = right e.2).card

/-- Accumulate defects while reading successive columns. -/
def hardinA229698TailDefects {q k : ℕ} (within across : Finset (Fin k × Fin k)) :
    hardinA229698Row q k → List (hardinA229698Row q k) → ℕ
  | _, [] => 0
  | left, right :: rest =>
      hardinA229698BondDefects across left right +
        hardinA229698BondDefects within right right +
        hardinA229698TailDefects within across right rest

def hardinA229698Defects {q k : ℕ} (within across : Finset (Fin k × Fin k)) :
    List (hardinA229698Row q k) → ℕ
  | [] => 0
  | first :: rest =>
      hardinA229698BondDefects within first first +
        hardinA229698TailDefects within across first rest

/-- Each smaller colour must occur earlier in the cell order. -/
def hardinA229698Canonical {Cell : Type*} [LT Cell] {q : ℕ} (A : Cell → Fin q) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- Row of the left column paired with row of the right column. -/
def hardinA229698Between : Finset (Fin 5 × Fin 5) :=
  {(0,0),(1,1),(2,2),(3,3),(4,4),(1,0),(2,1),(3,2),(4,3)}

/-- Canonical colourings with exactly two monochromatic bonds and no within-column bonds. -/
def hardinA229698Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 5 × Fin n → Fin 3 =>
    @hardinA229698Canonical (Fin 5 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardinA229698Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 5 × Fin n → Fin 3 =>
    hardinA229698Defects ∅ hardinA229698Between (List.ofFn fun j i => A (i, j)) = 2 ∧
    (@hardinA229698Canonical (Fin 5 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- OEIS A229698 at every index t + 28 for natural t. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (hardinA229698Count (t + 28) : ℤ) =
      48 * (hardinA229698Count (t + 27) : ℤ)
      - 960 * (hardinA229698Count (t + 26) : ℤ)
      + 10468 * (hardinA229698Count (t + 25) : ℤ)
      - 68685 * (hardinA229698Count (t + 24) : ℤ)
      + 282276 * (hardinA229698Count (t + 23) : ℤ)
      - 718624 * (hardinA229698Count (t + 22) : ℤ)
      + 997536 * (hardinA229698Count (t + 21) : ℤ)
      - 166467 * (hardinA229698Count (t + 20) : ℤ)
      - 2005784 * (hardinA229698Count (t + 19) : ℤ)
      + 3520224 * (hardinA229698Count (t + 18) : ℤ)
      - 1956780 * (hardinA229698Count (t + 17) : ℤ)
      - 1660207 * (hardinA229698Count (t + 16) : ℤ)
      + 3547332 * (hardinA229698Count (t + 15) : ℤ)
      - 2236608 * (hardinA229698Count (t + 14) : ℤ)
      - 28632 * (hardinA229698Count (t + 13) : ℤ)
      + 1014720 * (hardinA229698Count (t + 12) : ℤ)
      - 774528 * (hardinA229698Count (t + 11) : ℤ)
      + 307392 * (hardinA229698Count (t + 10) : ℤ)
      - 71424 * (hardinA229698Count (t + 9) : ℤ)
      + 9216 * (hardinA229698Count (t + 8) : ℤ)
      - 512 * (hardinA229698Count (t + 7) : ℤ)
