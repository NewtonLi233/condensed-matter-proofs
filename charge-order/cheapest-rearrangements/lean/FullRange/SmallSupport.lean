import FullRange.Defect
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Prod

namespace FullRange

/-- Directed exits from a finite subset of one triangular sublattice.
Coordinates are taken in the 60-degree basis of that sublattice. -/
def boundary (S : Finset LatticePt) (d : LatticePt) : ℕ :=
  (S.filter fun p => p + d ∉ S).card

def outgoing (S : Finset LatticePt) : ℕ :=
  boundary S (1,0) + boundary S (0,1) + boundary S (-1,1)

/-- For each of the three positive directions, each occupied site gives
one internal bond or one exit. Every undirected internal edge occurs once. -/
def internalCount (S : Finset LatticePt) (d : LatticePt) : ℕ :=
  (S.filter fun p => p + d ∈ S).card

def internalEdges (S : Finset LatticePt) : ℕ :=
  internalCount S (1,0) + internalCount S (0,1) + internalCount S (-1,1)

theorem outgoing_identity (S : Finset LatticePt) :
    internalEdges S + outgoing S = 3*S.card := by
  have h (d : LatticePt) : internalCount S d + boundary S d = S.card := by
    unfold internalCount boundary
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter_neg S S (fun p => p+d ∈ S)),
      Finset.filter_union_filter_neg_eq]
  have hu := h (1,0)
  have hv := h (0,1)
  have hd := h (-1,1)
  unfold internalEdges outgoing
  omega

/-- Each nonempty line has a final occupied site. The projection pi labels
the lines, and height increases strictly in direction d. -/
theorem line_exits (S : Finset LatticePt) (d : LatticePt)
    (pi height : LatticePt → ℤ)
    (hpi : ∀ p, pi (p+d) = pi p) (hstep : ∀ p, height p < height (p+d)) :
    (S.image pi).card ≤ boundary S d := by
  let F := S.filter (fun p => p+d ∉ S)
  have hsub : S.image pi ⊆ F.image pi := by
    intro i hi
    obtain ⟨p,hp,hpi'⟩ := Finset.mem_image.mp hi
    let D := S.filter (fun z => pi z = i)
    have hD : D.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp,hpi'⟩⟩
    obtain ⟨z,hz,hm⟩ := D.exists_max_image height hD
    obtain ⟨hzS,hzi⟩ := Finset.mem_filter.mp hz
    have hout : z+d ∉ S := by
      intro h
      exact (not_le.mpr (hstep z)) (hm _ (Finset.mem_filter.mpr ⟨h,(hpi z).trans hzi⟩))
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzS,hout⟩,hzi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Any two of the three projections identify the original lattice point. -/
theorem line_product (S : Finset LatticePt) (pi rho : LatticePt → ℤ)
    (h : ∀ p q, pi p = pi q → rho p = rho q → p = q) :
    S.card ≤ (S.image pi).card * (S.image rho).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => (pi p,rho p))
  · intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem pi hp,Finset.mem_image_of_mem rho hp⟩
  · intro p _ q _ he
    exact h p q (Prod.mk.inj he).1 (Prod.mk.inj he).2

theorem exit_products (S : Finset LatticePt) :
    let X := boundary S (1,0)
    let Y := boundary S (0,1)
    let Z := boundary S (-1,1)
    S.card ≤ X*Y ∧ S.card ≤ X*Z ∧ S.card ≤ Y*Z := by
  let diag := fun p : LatticePt => p.1+p.2
  have hu := line_exits S (1,0) Prod.snd Prod.fst
    (by rintro ⟨x,y⟩; change y+0=y; omega)
    (by rintro ⟨x,y⟩; change x<x+1; omega)
  have hv := line_exits S (0,1) Prod.fst Prod.snd
    (by rintro ⟨x,y⟩; change x+0=x; omega)
    (by rintro ⟨x,y⟩; change y<y+1; omega)
  have hd := line_exits S (-1,1) diag Prod.snd
    (by rintro ⟨x,y⟩; change x + -1 + (y+1) = x+y; omega)
    (by rintro ⟨x,y⟩; change y<y+1; omega)
  refine ⟨(line_product S Prod.snd Prod.fst ?_).trans (Nat.mul_le_mul hu hv),
    (line_product S Prod.snd diag ?_).trans (Nat.mul_le_mul hu hd),
    (line_product S Prod.fst diag ?_).trans (Nat.mul_le_mul hv hd)⟩
  · exact fun _ _ h₁ h₂ => Prod.ext h₂ h₁
  · rintro ⟨x,y⟩ ⟨z,w⟩ h₁ h₂
    change y = w at h₁
    change x+y = z+w at h₂
    rw [Prod.mk.injEq]
    omega
  · rintro ⟨x,y⟩ ⟨z,w⟩ h₁ h₂
    change x = z at h₁
    change x+y = z+w at h₂
    rw [Prod.mk.injEq]
    omega

theorem three_exit_counts {x y z : ℕ} (hxy : 5 ≤ x*y)
    (hxz : 5 ≤ x*z) (hyz : 5 ≤ y*z) : 8 ≤ x+y+z := by
  have lower (a b c : ℕ) (h : a+b+c ≤ 7) (hab : 5 ≤ a*b) (hac : 5 ≤ a*c) :
      3 ≤ a := by
    by_contra hn
    have h₂ : a ≤ 2 := by omega
    have hb := hab.trans (Nat.mul_le_mul_right b h₂)
    have hc := hac.trans (Nat.mul_le_mul_right c h₂)
    have h₁ : a ≤ 1 := by omega
    have hb' := hab.trans (Nat.mul_le_mul_right b h₁)
    have hc' := hac.trans (Nat.mul_le_mul_right c h₁)
    omega
  by_contra hn
  have hx := lower x y z (by omega) hxy hxz
  have hy := lower y x z (by omega) (by rw [Nat.mul_comm]; exact hxy) hyz
  have hz := lower z x y (by omega) (by rw [Nat.mul_comm]; exact hxz)
    (by rw [Nat.mul_comm]; exact hyz)
  omega

theorem eight_outgoing (S : Finset LatticePt) (hs : 5 ≤ S.card) :
    8 ≤ outgoing S := by
  obtain ⟨hxy,hxz,hyz⟩ := exit_products S
  exact three_exit_counts (hs.trans hxy) (hs.trans hxz) (hs.trans hyz)

/-- The two sets use independent sublattice coordinates. Occupations from
different colors are kept distinct even when their coordinate pairs match. -/
theorem eight_split (T U : Finset LatticePt) (hm : 5 ≤ T.card + U.card) :
    8 ≤ outgoing T + outgoing U := by
  obtain ⟨txy,txz,tyz⟩ := exit_products T
  obtain ⟨uxy,uxz,uyz⟩ := exit_products U
  have combine {x y z w : ℕ} (ht : T.card ≤ x*y) (hu : U.card ≤ z*w) :
      5 ≤ (x+z)*(y+w) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  have h := three_exit_counts (combine txy uxy) (combine txz uxz) (combine tyz uyz)
  unfold outgoing
  omega

/-- S records removed particles of the original color, and T and U record
added particles on the two other colors. The equality of the two counts
is neutrality. The bound on the total number of exits is an explicit input. -/
theorem small_support (S T U : Finset LatticePt) {m a : ℕ}
    (hs : S.card = m) (ht : T.card + U.card = m)
    (hloss : outgoing S + outgoing T + outgoing U ≤ 5*a)
    (ha : 5*a ≤ 15) : m ≤ 4 := by
  by_contra hn
  have h₁ := eight_outgoing S (by omega)
  have h₂ := eight_split T U (by omega)
  omega

end FullRange

