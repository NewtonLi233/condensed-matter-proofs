import Stripe.LocalDefs

/-!
# Periodic copies of one fixed finite edit

For each sufficiently large even side the support injects into the torus.
For any fixed displacement, enlarging the finite set by the corresponding
translate gives exact agreement of the two correlation corrections.
-/

noncomputable section
namespace Stripe.Local
open Finset Filter

def size (n : ℕ) : ℕ := 2*(n+1)

instance (n : ℕ) : NeZero (size n) := ⟨by unfold size; omega⟩

theorem size_even (n : ℕ) : 2 ∣ size n := dvd_mul_right _ _

theorem eventual_injective (S : Finset Site) :
    ∀ᶠ n : ℕ in atTop, Set.InjOn (red (size n)) (S : Set Site) := by
  let R := S.sup (fun p => max p.1.natAbs p.2.natAbs)
  have bound (x : Site) (hx : x ∈ S) : x.1.natAbs ≤ R ∧ x.2.natAbs ≤ R :=
    max_le_iff.mp (le_sup (f := fun p : Site => max p.1.natAbs p.2.natAbs) hx)
  filter_upwards [eventually_ge_atTop R] with n hn
  have hc (a b : ℤ) (ha : a.natAbs ≤ R) (hb : b.natAbs ≤ R)
      (he : (a : ZMod (size n)) = (b : ZMod (size n))) : a = b := by
    have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff a b _).mp he)
    have hl : (b-a).natAbs < (size n : ℤ).natAbs := by
      unfold size
      omega
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl)).symm
  intro x hx y hy he
  have hb := bound x hx
  have hb' := bound y hy
  exact Prod.ext (hc _ _ hb.1 hb'.1 (congrArg Prod.fst he))
    (hc _ _ hb.2 hb'.2 (congrArg Prod.snd he))

def baseline (A : Motif) (n : ℕ) : Cell (size n) → ℝ := liftOcc (size_even n) A

theorem baseline_reference (A : Motif) (n : ℕ) (p : Site) :
    baseline A n (red (size n) p) = reference A p := by
  unfold baseline liftOcc reference
  congr 1
  change (ZMod.castHom (size_even n) (ZMod 2) (p.1:ZMod (size n)),
    ZMod.castHom (size_even n) (ZMod 2) (p.2:ZMod (size n))) = _
  rw [map_intCast,map_intCast]
  rfl

theorem baseline_binary (A : Motif) (n : ℕ) : IsBinary (baseline A n) :=
  liftOcc_binary _ _

theorem baseline_period (A : Motif) (n : ℕ) : periodTwo (baseline A n) :=
  liftOcc_period _ _

theorem baseline_density (A : Motif) (n : ℕ) : density (baseline A n) = (A.card:ℝ)/4 :=
  liftOcc_density _ _

namespace Edit
variable {A : Motif} {d : Site → ℝ} (hd : Edit A d)
include hd

def transfer (n : ℕ) (q : Cell (size n)) : ℝ :=
  ∑ p ∈ hd.sites, if red (size n) p = q then d p else 0

def copied (n : ℕ) (q : Cell (size n)) : ℝ := baseline A n q + hd.transfer n q

theorem transfer_sum (n : ℕ) (f : Cell (size n) → ℝ) :
    (∑ q, hd.transfer n q * f q) = ∑ p ∈ hd.sites, d p * f (red (size n) p) := by
  simp only [transfer,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_ite_eq]

theorem sum_transfer (n : ℕ) : (∑ q, hd.transfer n q) = ∑' p, d p := by
  simpa only [mul_one,hd.count] using hd.transfer_sum n (fun _ => 1)

theorem population (n : ℕ) :
    volume (size n) * (density (hd.copied n) - density (baseline A n)) = ∑' p, d p := by
  rw [mul_sub,← total_population,← total_population]
  simp only [copied,sum_add_distrib,hd.sum_transfer,add_sub_cancel_left]

theorem density_eq (hzero : (∑' p, d p) = 0) (n : ℕ) :
    density (hd.copied n) = density (baseline A n) := by
  simp only [density,copied,sum_add_distrib,hd.sum_transfer,hzero,add_zero]

theorem transfer_eq {n : ℕ} {T : Finset Site} (hT : hd.sites ⊆ T)
    (hi : Set.InjOn (red (size n)) (T : Set Site)) {p : Site} (hp : p ∈ T) :
    hd.transfer n (red (size n) p) = d p := by
  unfold transfer
  rw [sum_eq_single p]
  · simp
  · intro q hq hne
    exact if_neg (fun e => hne (hi (hT hq) hp e))
  · intro hout
    simp [hd.off hout]

theorem copied_eq {n : ℕ} {T : Finset Site} (hT : hd.sites ⊆ T)
    (hi : Set.InjOn (red (size n)) (T : Set Site)) {p : Site} (hp : p ∈ T) :
    hd.copied n (red (size n) p) = edited A d p := by
  rw [copied,baseline_reference,hd.transfer_eq hT hi hp]
  rfl

theorem copied_binary {n : ℕ} (hi : Set.InjOn (red (size n)) (hd.sites : Set Site)) :
    IsBinary (hd.copied n) := by
  intro q
  by_cases h : q ∈ hd.sites.image (red (size n))
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [hd.copied_eq (Subset.refl _) hi hp]
    exact hd.binary _
  · have hu : hd.transfer n q = 0 := Finset.sum_eq_zero fun p hp =>
      if_neg (fun e => h (mem_image.mpr ⟨p,hp,e⟩))
    rw [copied,hu,add_zero]
    exact baseline_binary A n q

theorem eventually_binary : ∀ᶠ n : ℕ in atTop, IsBinary (hd.copied n) :=
  (eventual_injective hd.sites).mono fun _ hi => hd.copied_binary hi

def correction (n : ℕ) (v : Site) : ℝ :=
  corr (hd.copied n) (red (size n) v) - corr (baseline A n) (red (size n) v)

theorem correction_formula (n : ℕ) (v : Site) :
    hd.correction n v = ∑ p ∈ hd.sites, d p *
      (hd.copied n (red (size n) (p+v)) + reference A (p-v)) := by
  let w := red (size n) v
  let B := baseline A n
  let F := hd.copied n
  let D := hd.transfer n
  have h (q : Cell (size n)) : F q = B q + D q := rfl
  have e : (∑ q, B q * D (q+w)) = ∑ q, D q * B (q-w) := by
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ (fun q => ?_)
    simp only [Equiv.coe_addRight,add_sub_cancel_right,mul_comm]
  calc
    hd.correction n v = (∑ q, D q * F (q+w)) + ∑ q, B q * D (q+w) := by
      change (∑ q, F q * F (q+w)) - (∑ q, B q * B (q+w)) = _
      rw [← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      simp only [h]
      ring
    _ = ∑ q, D q * (F (q+w) + B (q-w)) := by rw [e]; simp only [mul_add,sum_add_distrib]
    _ = _ := by
      rw [hd.transfer_sum n (fun x => F (x+w) + B (x-w))]
      apply sum_congr rfl
      intro p _
      unfold B F w
      rw [← red_plus,← red_minus,baseline_reference]

theorem correction_eventually (v : Site) :
    ∀ᶠ n : ℕ in atTop, hd.correction n v = deltaCorr A d v := by
  let T := hd.sites ∪ hd.sites.image (fun x => x+v)
  filter_upwards [eventual_injective T] with n hi
  rw [hd.correction_formula,hd.deltaCorr_eq]
  apply sum_congr rfl
  intro p hp
  rw [hd.copied_eq (T := T) subset_union_left hi (mem_union_right _ (mem_image_of_mem _ hp))]

theorem correction_bound {n : ℕ} (h : IsBinary (hd.copied n)) (v : Site) :
    |hd.correction n v| ≤ (hd.sites.card:ℝ)*2 := by
  rw [hd.correction_formula]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun p _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul (hd.d_abs p) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rcases h (red (size n) (p+v)) with e|e <;> rcases reference_binary A (p-v) with g|g <;>
    rw [e,g] <;> norm_num

end Edit
end Stripe.Local
