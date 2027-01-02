import Stripe.Gas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
# Open boxes and periodic restrictions

The argument n indexes the square [0,n]² of side n+1. The open pair sum
requires both endpoints inside the box. Energies and defects are per site.
-/
noncomputable section
namespace Stripe
open Finset

def BinaryField (η : Site → ℝ) : Prop := ∀ x, η x = 0 ∨ η x = 1
def boxAxis (n : ℕ) : Finset ℤ := Icc 0 (n:ℤ)
def boxSites (n : ℕ) : Finset Site := boxAxis n ×ˢ boxAxis n
def boxVolume (n : ℕ) : ℝ := volume (n+1)
theorem boxVolume_pos (n : ℕ) : 0 < boxVolume n := volume_pos _

def boxPoint (n : ℕ) (p : Cell (n+1)) : Site := (p.1.val,p.2.val)
def restrictBox (n : ℕ) (η : Site → ℝ) : Cell (n+1) → ℝ := η ∘ boxPoint n
def boxMean (n : ℕ) (f : Site → ℝ) : ℝ := (∑ x ∈ boxSites n, f x) / boxVolume n
def openDensity (n : ℕ) (η : Site → ℝ) : ℝ := boxMean n η

def openEnergy (n : ℕ) (V η : Site → ℝ) : ℝ :=
  (∑ x ∈ boxSites n, ∑ y ∈ boxSites n, V (y-x) * (η x * η y)) / boxVolume n

def openCorr (n : ℕ) (η : Site → ℝ) (v : Site) : ℝ :=
  ∑ x ∈ boxSites n, if x+v ∈ boxSites n then η x * η (x+v) else 0

def openDiffSq (n : ℕ) (η : Site → ℝ) (v : Site) : ℝ :=
  ∑ x ∈ boxSites n, if x+v ∈ boxSites n then (η (x+v) - η x)^2 else 0

def openDefects (n : ℕ) (η : Site → ℝ) : ℝ :=
  (openDiffSq n η (2,0) + openDiffSq n η (0,2) + openDiffSq n η (2,-2)) / boxVolume n

def boxMiss (n : ℕ) (v : Site) : Finset Site :=
  (boxSites n).filter (fun x => x+v ∉ boxSites n)

def boundaryFrac (n : ℕ) (v : Site) : ℝ :=
  min 1 (((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))

def boxError (n : ℕ) (V : Site → ℝ) : ℝ := ∑' v, |V v| * boundaryFrac n v

theorem boxAxis_card (n : ℕ) : (boxAxis n).card = n+1 := by
  rw [boxAxis,Int.card_Icc]
  omega

theorem boxSites_card (n : ℕ) : (boxSites n).card = (n+1)^2 := by
  rw [boxSites,card_product,boxAxis_card,sq]

theorem boxVolume_eq (n : ℕ) : boxVolume n = ((boxSites n).card : ℝ) := by
  rw [boxVolume,volume_eq,boxSites_card,Nat.cast_pow]

theorem boxSites_mem (n : ℕ) (x : Site) :
    x ∈ boxSites n ↔ (0 ≤ x.1 ∧ x.1 ≤ (n:ℤ)) ∧ (0 ≤ x.2 ∧ x.2 ≤ (n:ℤ)) := by
  simp only [boxSites,boxAxis,mem_product,mem_Icc]

theorem boxPoint_mem (n : ℕ) (p : Cell (n+1)) : boxPoint n p ∈ boxSites n := by
  have h1 := p.1.val_lt
  have h2 := p.2.val_lt
  rw [boxSites_mem]
  simp only [boxPoint]
  omega

theorem red_boxPoint (n : ℕ) (p : Cell (n+1)) : red (n+1) (boxPoint n p) = p := by
  simp [red,boxPoint,ZMod.natCast_zmod_val]

theorem boxPoint_red (n : ℕ) {x : Site} (hx : x ∈ boxSites n) :
    boxPoint n (red (n+1) x) = x := by
  rw [boxSites_mem] at hx
  have h (a : ℤ) (ha : 0 ≤ a ∧ a ≤ (n:ℤ)) :
      ((((a : ZMod (n+1)).val) : ℕ) : ℤ) = a := by
    have he : (a : ZMod (n+1)) = (a.toNat : ZMod (n+1)) := by
      conv_lhs => rw [← Int.toNat_of_nonneg ha.1]
      rw [Int.cast_natCast]
    rw [he,ZMod.val_natCast_of_lt (by omega),Int.toNat_of_nonneg ha.1]
  exact Prod.ext (h _ hx.1) (h _ hx.2)

theorem red_add_box (n : ℕ) (x y : Site) : red n (x+y) = red n x + red n y := by
  simp [red,Prod.mk_add_mk]

theorem sum_on_box (n : ℕ) (g : Cell (n+1) → ℝ) :
    (∑ p : Cell (n+1), g p) = ∑ x ∈ boxSites n, g (red (n+1) x) := by
  exact sum_bij' (fun p _ => boxPoint n p) (fun x _ => red (n+1) x)
    (fun p _ => boxPoint_mem n p) (fun _ _ => mem_univ _)
    (fun p _ => red_boxPoint n p) (fun _ h => boxPoint_red n h)
    (fun p _ => congrArg g (red_boxPoint n p).symm)

theorem sum_restrictBox (n : ℕ) (η : Site → ℝ) :
    (∑ p, restrictBox n η p) = ∑ x ∈ boxSites n, η x := by
  rw [sum_on_box n]
  apply sum_congr rfl
  intro x h
  exact congrArg η (boxPoint_red n h)

theorem density_restrict (n : ℕ) (η : Site → ℝ) :
    density (restrictBox n η) = openDensity n η := by
  rw [density,sum_restrictBox]
  rfl

theorem BinaryField.restrict {η : Site → ℝ} (h : BinaryField η) (n : ℕ) :
    IsBinary (restrictBox n η) := fun p => h (boxPoint n p)

theorem BinaryField.bounds {η : Site → ℝ} (h : BinaryField η) (p : Site) :
    0 ≤ η p ∧ η p ≤ 1 := by rcases h p with he|he <;> simp [he]

theorem box_axis_miss (n : ℕ) (u : ℤ) :
    ((boxAxis n).filter (fun x => x+u ∉ boxAxis n)).card ≤ u.natAbs := by
  by_cases hu : 0 ≤ u
  · refine (card_le_card (t := Icc ((n:ℤ)+1-u) (n:ℤ)) ?_).trans ?_
    · intro x hx
      simp only [boxAxis,mem_filter,mem_Icc] at hx ⊢
      omega
    · rw [Int.card_Icc]
      omega
  · refine (card_le_card (t := Icc (0:ℤ) (-u-1)) ?_).trans ?_
    · intro x hx
      simp only [boxAxis,mem_filter,mem_Icc] at hx ⊢
      omega
    · rw [Int.card_Icc]
      omega

theorem box_miss_card (n : ℕ) (v : Site) :
    (boxMiss n v).card ≤ (v.1.natAbs + v.2.natAbs) * (n+1) := by
  let A (u : ℤ) := (boxAxis n).filter (fun x => x+u ∉ boxAxis n)
  have ht : boxMiss n v ⊆ (A v.1 ×ˢ boxAxis n) ∪ (boxAxis n ×ˢ A v.2) := by
    intro x hx
    simp only [boxMiss,A,mem_filter,boxSites,mem_product,mem_union,Prod.fst_add,Prod.snd_add] at hx ⊢
    by_cases h : x.1+v.1 ∈ boxAxis n
    · exact Or.inr ⟨hx.1.1,hx.1.2,fun e => hx.2 ⟨h,e⟩⟩
    · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.1.2⟩
  refine (card_le_card ht).trans ((card_union_le _ _).trans ?_)
  rw [card_product,card_product,boxAxis_card, Nat.mul_comm (n+1), Nat.add_mul v.1.natAbs]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (box_axis_miss n _))
    (Nat.mul_le_mul_right _ (box_axis_miss n _))

theorem box_miss_fraction (n : ℕ) (v : Site) :
    ((boxMiss n v).card : ℝ) / boxVolume n ≤ boundaryFrac n v := by
  apply le_min
  · rw [div_le_iff₀ (boxVolume_pos n),one_mul,boxVolume_eq]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  · have hpos : (0:ℝ) < ((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [boxVolume,volume_eq,sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ hpos).mpr (by exact_mod_cast box_miss_card n v)) hpos.le

end Stripe
