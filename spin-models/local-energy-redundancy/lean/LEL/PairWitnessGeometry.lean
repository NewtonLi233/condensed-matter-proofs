import LEL.EffectiveLower
import LEL.Symmetry
import Mathlib.Tactic.Ring

/-!
# Detecting inequivalent placements with at most two marked sites

A finite group of lattice automorphisms preserves a positive integer
quadratic form, obtained by summing the Euclidean coordinate form over
the group. If a nonzero translation matches every singleton by a group
element, the singleton sites lie on a common affine line. On that line
two distinct radii force a matching of the two sites pointwise, hence
on the entire line. A single radius permits at most two sites.

The argument uses two lattice coordinates. It does not require the
automorphisms to preserve a specified choice of metric.
-/

noncomputable section
namespace LEL
open Finset

namespace PairGeometry

variable {T : Patch} {K : Finset Sym}

/-- The positive form obtained by summing over the finite ambient point group. -/
def innerSum (K : Finset Sym) (x y : Site) : ℤ :=
  ∑ g : ↥K, ((g.val x).1 * (g.val y).1 + (g.val x).2 * (g.val y).2)

def radiusSq (K : Finset Sym) (x : Site) : ℤ := innerSum K x x

theorem radiusSq_pos (H : PointGroup T K) (x : Site) (hx : x ≠ 0) : 0 < radiusSq K x := by
  unfold radiusSq innerSum
  refine sum_pos' (fun g _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) ?_
  refine ⟨⟨_, H.one⟩, mem_univ _, ?_⟩
  change 0 < x.1 * x.1 + x.2 * x.2
  by_cases h : x.1 = 0
  · have hy : x.2 ≠ 0 := fun he => hx (Prod.ext h he)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hy)
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem radiusSq_preserved (H : PointGroup T K) (g : Sym) (hg : g ∈ K) (x : Site) :
    radiusSq K (g x) = radiusSq K x := by
  unfold radiusSq innerSum
  exact Fintype.sum_equiv (H.left ⟨g, hg⟩) _ _ (fun _ => rfl)

private theorem inner_add (K : Finset Sym) (v a b : Site) :
    innerSum K v (a+b) = innerSum K v a + innerSum K v b := by
  unfold innerSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [map_add, Prod.fst_add, Prod.snd_add]
  ring

private theorem inner_sub (K : Finset Sym) (v a b : Site) :
    innerSum K v (a-b) = innerSum K v a - innerSum K v b := by
  rw [eq_sub_iff_add_eq, ← inner_add, sub_add_cancel]

private theorem inner_smul (K : Finset Sym) (v : Site) (c : ℤ) (x : Site) :
    innerSum K v (c • x) = c * innerSum K v x := by
  unfold innerSum
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  rw [map_zsmul]
  change (g.val v).1 * (c * (g.val x).1) + (g.val v).2 * (c * (g.val x).2) = _
  ring

private theorem radiusSq_add (K : Finset Sym) (a b : Site) :
    radiusSq K (a+b) = radiusSq K a + 2*innerSum K a b + radiusSq K b := by
  unfold radiusSq innerSum
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [map_add, Prod.fst_add, Prod.snd_add]
  ring

private theorem radiusSq_smul (K : Finset Sym) (c : ℤ) (x : Site) :
    radiusSq K (c • x) = c * (c * radiusSq K x) := by
  unfold radiusSq innerSum
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro g _
  rw [map_zsmul]
  change c * (g.val x).1 * (c * (g.val x).1) + c * (g.val x).2 * (c * (g.val x).2) = _
  ring

private theorem perpendicular {v p q : Site}
    (hp : radiusSq K (p+v) = radiusSq K p)
    (hq : radiusSq K (q+v) = radiusSq K q) :
    innerSum K v (q-p) = 0 := by
  rw [add_comm p v, radiusSq_add] at hp
  rw [add_comm q v, radiusSq_add] at hq
  rw [inner_sub]
  omega

private def wedge (u w : Site) : ℤ := u.1*w.2 - u.2*w.1

private theorem decompose (u w v : Site) :
    wedge u w • v = wedge v w • u + wedge u v • w := by
  apply Prod.ext
  · change wedge u w * v.1 = wedge v w * u.1 + wedge u v * w.1
    unfold wedge
    ring
  · change wedge u w * v.2 = wedge v w * u.2 + wedge u v * w.2
    unfold wedge
    ring

private theorem scalar_cancel {c : ℤ} (hc : c ≠ 0) {x y : Site}
    (he : c • x = c • y) : x = y :=
  Prod.ext (mul_left_cancel₀ hc (congrArg Prod.fst he))
    (mul_left_cancel₀ hc (congrArg Prod.snd he))

private theorem dependence (H : PointGroup T K) {u w v : Site}
    (hv : v ≠ 0) (hu : u ≠ 0) (h1 : innerSum K v u = 0) (h2 : innerSum K v w = 0) :
    ∃ c d : ℤ, c ≠ 0 ∧ c • w = d • u := by
  have h := congrArg (innerSum K v) (decompose u w v)
  rw [inner_smul, inner_add, inner_smul, inner_smul, h1, h2, mul_zero, mul_zero, add_zero] at h
  have hz : wedge u w = 0 := (mul_eq_zero.mp h).resolve_right (radiusSq_pos H v hv).ne'
  have he : u.1 * w.2 = u.2 * w.1 := sub_eq_zero.mp hz
  by_cases h0 : u.1 = 0
  · have hne : u.2 ≠ 0 := fun e => hu (Prod.ext h0 e)
    exact ⟨u.2, w.2, hne, Prod.ext (he.symm.trans (mul_comm _ _)) (mul_comm _ _)⟩
  · exact ⟨u.1, w.1, h0, Prod.ext (mul_comm _ _) (he.trans (mul_comm _ _))⟩

/-- A linear map agreeing with translation at two distinct eligible sites
    agrees with it on every eligible site of the same bisector line. -/
theorem forced_match (H : PointGroup T K) {v p q x : Site}
    (hv : v ≠ 0) (hne : q ≠ p)
    (hp : radiusSq K (p+v) = radiusSq K p)
    (hq : radiusSq K (q+v) = radiusSq K q)
    (hx : radiusSq K (x+v) = radiusSq K x)
    (g : Sym) (gp : g p = p+v) (gq : g q = q+v) : g x = x+v := by
  obtain ⟨c, d, hc, he⟩ := dependence H hv (sub_ne_zero.mpr hne)
    (perpendicular hp hq) (perpendicular hp hx)
  have hfix : g (q-p) = q-p := by rw [map_sub, gp, gq, add_sub_add_right_eq_sub]
  have h : g (x-p) = x-p := by
    apply scalar_cancel hc
    rw [← map_zsmul, he, map_zsmul, hfix]
  rw [map_sub, gp, sub_eq_iff_eq_add] at h
  rw [h, ← add_assoc, sub_add_cancel]

private theorem chord {p y : Site} (hy : radiusSq K y = radiusSq K p) :
    radiusSq K (y-p) = -(2 * innerSum K p (y-p)) := by
  have h := radiusSq_add K p (y-p)
  rw [add_sub_cancel, hy] at h
  omega

/-- The same positive quadratic radius cuts a bisector line in at most two points. -/
theorem two_at_radius (H : PointGroup T K) {v p q x : Site}
    (hv : v ≠ 0) (hne : q ≠ p)
    (hp : radiusSq K (p+v) = radiusSq K p)
    (hq : radiusSq K (q+v) = radiusSq K q)
    (hx : radiusSq K (x+v) = radiusSq K x)
    (hrq : radiusSq K q = radiusSq K p)
    (hrx : radiusSq K x = radiusSq K p) : x = p ∨ x = q := by
  by_cases hex : x = p
  · exact Or.inl hex
  right
  obtain ⟨c, d, hc, he⟩ := dependence H hv (sub_ne_zero.mpr hne)
    (perpendicular hp hq) (perpendicular hp hx)
  have hi := congrArg (innerSum K p) he
  rw [inner_smul, inner_smul] at hi
  have h1 : c * radiusSq K (x-p) = d * radiusSq K (q-p) := by
    rw [chord hrx, chord hrq]
    calc
      _ = -(2 * (c * innerSum K p (x-p))) := by ring
      _ = _ := by rw [hi]; ring
  have h2 := congrArg (radiusSq K) he
  rw [radiusSq_smul, radiusSq_smul, ← h1] at h2
  have heq : c = d := mul_right_cancel₀
    (mul_ne_zero hc (radiusSq_pos H _ (sub_ne_zero.mpr hex)).ne') h2
  rw [← heq] at he
  exact sub_left_inj.mp (scalar_cancel hc he)

end PairGeometry
end LEL
