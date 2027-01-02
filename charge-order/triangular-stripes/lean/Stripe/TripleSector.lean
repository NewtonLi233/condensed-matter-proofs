import Stripe.TripleWindowPhysical
import Stripe.ChargeUpper

/-!
# Existence of canonical gap values for integer occupation spaces

The cap at a fixed particle number is automatic even if no site cap was
imposed. All admissible configurations in a nonempty sector can therefore
be encoded by a finite product. For fillings strictly between zero and one,
the adjacent sectors contain binary trial configurations.
-/
noncomputable section
namespace Stripe
open Finset
open scoped Classical
variable {L : ℕ} [NeZero L] {P : (Cell L → ℝ) → Prop} {V : Site → ℝ}
variable {ν g g' : ℝ} {f z : Cell L → ℝ}

def OccupationFamily (P : (Cell L → ℝ) → Prop) : Prop :=
  (∀ f, IsBinary f → P f) ∧ (∀ f, P f → IsOccupation f)

omit [NeZero L] in
theorem occupation_family : OccupationFamily (L := L) IsOccupation :=
  ⟨fun _ h => h.occupation,fun _ h => h⟩

omit [NeZero L] in
theorem twoFlavor_family : OccupationFamily (L := L) IsTwoFlavor :=
  ⟨fun _ h => h.twoFlavor,fun _ h => h.1⟩

omit [NeZero L] in
theorem binary_family : OccupationFamily (L := L) IsBinary :=
  ⟨fun _ h => h,fun _ h => h.occupation⟩

theorem occupation_sector_minimum (V : Site → ℝ)
    (hI : ∀ f, P f → IsOccupation f) (hf : ∃ f, P f ∧ density f = ν) :
    ∃ f, OccupationMinimizes P V ν f := by
  let M := ⌈volume L * ν⌉₊
  let lift := fun (v : Cell L → Fin (M+1)) (x : Cell L) => ((v x).val : ℝ)
  let pool := (univ.image lift).filter (fun f => P f ∧ density f = ν)
  have hmem (f : Cell L → ℝ) (hp : P f) (hd : density f = ν) : f ∈ pool := by
    have ho := hI f hp
    have hv (x : Cell L) : ∃ j : Fin (M+1), (j.val:ℝ) = f x := by
      obtain ⟨k,hk⟩ := ho x
      have hle : f x ≤ ∑ y, f y :=
        single_le_sum (f := f) (fun y _ => ho.nonneg y) (mem_univ x)
      rw [total_population,hd,hk] at hle
      have hk' : k ≤ M := by
        have hh : (k:ℝ) ≤ M := hle.trans (Nat.le_ceil _)
        exact_mod_cast hh
      exact ⟨⟨k,Nat.lt_succ_of_le hk'⟩,hk.symm⟩
    choose v hv using hv
    exact mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_univ _,funext hv⟩,hp,hd⟩
  obtain ⟨q,hq,hd⟩ := hf
  obtain ⟨f,hf,hm⟩ := Finset.exists_min_image pool (energy V) ⟨q,hmem q hq hd⟩
  obtain ⟨_,hp,hd'⟩ := mem_filter.mp hf
  exact ⟨f,hp,hd',fun g hg hgd => hm _ (hmem g hg hgd)⟩

theorem IsOccupation.binary_minimum (hf : IsOccupation f)
    (V : Site → ℝ) (hd : density f = ν) (h1 : ν ≤ 1) :
    ∃ q : Cell L → ℝ, Minimizes V ν q := by
  choose n hn using hf
  have he : ((∑ x, n x : ℕ):ℝ) = volume L * ν := by
    rw [Nat.cast_sum,← hd,← total_population]
    exact Finset.sum_congr rfl (fun x _ => (hn x).symm)
  have hb : (∑ x, n x) ≤ Fintype.card (Cell L) := by
    have hh : ((∑ x, n x : ℕ):ℝ) ≤ volume L := by
      rw [he]
      exact mul_le_of_le_one_right (volume_pos L).le h1
    unfold volume at hh
    exact_mod_cast hh
  have ht := sector_minimum V _ hb
  rw [he,mul_div_cancel_left₀ _ (volume_pos L).ne'] at ht
  exact ht

def IsOccupationGap (P : (Cell L → ℝ) → Prop) (V : Site → ℝ) (ν g : ℝ) : Prop :=
  ∃ fp f₀ fm : Cell L → ℝ,
    OccupationMinimizes P V (ν + 1 / volume L) fp ∧
    OccupationMinimizes P V ν f₀ ∧ OccupationMinimizes P V (ν - 1 / volume L) fm ∧
    g = Ephys V fp + Ephys V fm - 2 * Ephys V f₀

theorem binary_gap_iff : IsOccupationGap (L := L) IsBinary V ν g ↔ IsChargeGap V L ν g :=
  Iff.rfl

theorem OccupationMinimizes.physical_le (hf : OccupationMinimizes P V ν f)
    (hz : P z) (hd : density z = ν) : Ephys V f ≤ Ephys V z := by
  rw [Ephys,Ephys,hf.2.1,hd]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (hf.2.2 z hz hd) _) (by norm_num)

theorem OccupationMinimizes.physical_eq (hf : OccupationMinimizes P V ν f)
    (hz : OccupationMinimizes P V ν z) : Ephys V f = Ephys V z :=
  le_antisymm (hf.physical_le hz.1 hz.2.1) (hz.physical_le hf.1 hf.2.1)

theorem IsOccupationGap.unique (h : IsOccupationGap P V ν g)
    (h' : IsOccupationGap P V ν g') : g = g' := by
  obtain ⟨_,_,_,hp,hf,hm,rfl⟩ := h
  obtain ⟨_,_,_,hp',hf',hm',rfl⟩ := h'
  rw [hp.physical_eq hp',hf.physical_eq hf',hm.physical_eq hm']

theorem occupation_gap_exists (V : Site → ℝ) (hP : OccupationFamily P)
    (h0 : 0 < ν) (h1 : ν < 1) (hf : ∃ f, P f ∧ density f = ν) :
    ∃! g : ℝ, IsOccupationGap P V ν g := by
  obtain ⟨q,hq,hd⟩ := hf
  obtain ⟨p,r,m,hp,hr,hm⟩ := adjacent_sectors h0 h1 ((hP.2 q hq).binary_minimum V hd h1.le)
  obtain ⟨fp,hfp⟩ := occupation_sector_minimum V hP.2 ⟨p,hP.1 _ hp.1,hp.2.1⟩
  obtain ⟨f₀,hf₀⟩ := occupation_sector_minimum V hP.2 ⟨r,hP.1 _ hr.1,hr.2.1⟩
  obtain ⟨fm,hfm⟩ := occupation_sector_minimum V hP.2 ⟨m,hP.1 _ hm.1,hm.2.1⟩
  have hg : IsOccupationGap P V ν (Ephys V fp + Ephys V fm - 2 * Ephys V f₀) :=
    ⟨fp,f₀,fm,hfp,hf₀,hfm,rfl⟩
  exact ⟨_,hg,fun _ h => h.unique hg⟩

end Stripe
