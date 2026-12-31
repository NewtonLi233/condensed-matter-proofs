import FlatBand.Graph

namespace FlatBand

variable {n : ℕ}

/-- Mixed-radix construction. A first difference determines the index
difference modulo 2n, then the quadratic term determines the index sum. -/
def longP (i : Fin n) : ℤ :=
  (i.val : ℤ) + 2 * (n : ℤ) * ((i.val : ℤ) * (i.val - 1 : ℤ))

def longQ (i : Fin n) : ℤ := 2 * (n : ℤ) * longP i

theorem small_residue (i j k l : Fin n)
    (hd : 2 * (n : ℤ) ∣ ((i.val : ℤ) - j.val) - ((k.val : ℤ) - l.val)) :
    (i.val : ℤ) - j.val = (k.val : ℤ) - l.val := by
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

theorem longP_diff (i j k l : Fin n) (h : longP i - longP j = longP k - longP l) :
    (i.val : ℤ) - j.val = (k.val : ℤ) - l.val := by
  apply small_residue
  refine ⟨((k.val : ℤ)*(k.val - 1) - (l.val : ℤ)*(l.val - 1)) -
          ((i.val : ℤ)*(i.val - 1) - (j.val : ℤ)*(j.val - 1)), ?_⟩
  unfold longP at h
  linear_combination h

theorem longP_ruler (n : ℕ) : Ruler (@longP n) := by
  constructor
  · intro i j h
    have := longP_diff i j j j (by rw [h])
    omega
  · intro i j k l hn _ he
    have hd := longP_diff i j k l he
    have hne : 2 * (n : ℤ) * ((i.val : ℤ) - j.val) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    have hs : (i.val : ℤ) + j.val - 1 = (k.val : ℤ) + l.val - 1 := by
      apply mul_left_cancel₀ hne
      unfold longP at he
      linear_combination he - (1 + 2 * (n : ℤ) * ((k.val : ℤ) + l.val - 1)) * hd
    constructor <;> omega

theorem longQ_ruler (n : ℕ) : Ruler (@longQ n) := by
  constructor
  · intro i j he
    have hi := i.isLt
    exact (longP_ruler n).1 (mul_left_cancel₀ (show 2 * (n : ℤ) ≠ 0 by omega) he)
  · intro i j k l hij hkl he
    have hi := i.isLt
    unfold longQ at he
    rw [← mul_sub, ← mul_sub] at he
    exact (longP_ruler n).2 i j k l hij hkl (mul_left_cancel₀ (by omega) he)

theorem long_mixed (n : ℕ) : Mixed (@longP n) longQ := by
  intro i j k l h
  have hr : (i.val : ℤ) - j.val = (k.val : ℤ) - j.val := by
    apply small_residue
    refine ⟨(longP j - longP l) + (k.val : ℤ)*(k.val - 1) - (i.val : ℤ)*(i.val - 1), ?_⟩
    unfold longQ at h
    unfold longP at h ⊢
    linear_combination h
  have hik : i = k := by omega
  subst k
  exact ⟨rfl, (longQ_ruler n).1 (by omega)⟩

def family (n : ℕ) (hn : 2 ≤ n) : Marks n where
  p := longP
  q := longQ
  hp := longP_ruler n
  hq := longQ_ruler n
  hc := long_mixed n
  step := by
    rw [mem_inside]
    exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp, by simp [longP]⟩
  bridge := by
    rw [mem_between]
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp [longQ, longP]⟩

/-- Short explicit example, with all three displacement sets in [-7,7]. -/
def sampleP (i : Fin 3) : ℤ := if i.val = 2 then 4 else i.val
def sampleQ (i : Fin 3) : ℤ := if i.val = 2 then 7 else 2 * (i.val : ℤ)

def exampleThree : Marks 3 where
  p := sampleP
  q := sampleQ
  hp := by unfold Ruler Function.Injective; decide
  hq := by unfold Ruler Function.Injective; decide
  hc := by unfold Mixed; decide
  step := by rw [mem_inside]; exact ⟨1,0,by decide,by decide⟩
  bridge := by rw [mem_between]; exact ⟨0,0,by decide⟩

end FlatBand
