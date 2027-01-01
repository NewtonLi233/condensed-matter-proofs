import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace FullRange

abbrev LatticePt := ℤ × ℤ

def ExactlyOne (p q r : Prop) : Prop :=
  (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (¬ p ∧ ¬ q ∧ r)

/-- A single nonzero summand cannot cancel. This is the only property
of a defect field used by the geometric argument. -/
def Forced (S T : Finset LatticePt) (d : ℤ) : Prop :=
  ∀ x y : ℤ, ExactlyOne ((x,y) ∈ S) ((x-d,y) ∈ S) ((x,y-d) ∈ S) → (x,y) ∈ T

def AreNeighbors (p q : LatticePt) : Prop :=
  (p.1-q.1 = 1 ∧ p.2-q.2 = 0) ∨ (p.1-q.1 = -1 ∧ p.2-q.2 = 0) ∨
  (p.1-q.1 = 0 ∧ p.2-q.2 = 1) ∨ (p.1-q.1 = 0 ∧ p.2-q.2 = -1) ∨
  (p.1-q.1 = 1 ∧ p.2-q.2 = -1) ∨ (p.1-q.1 = -1 ∧ p.2-q.2 = 1)

variable {S T U : Finset LatticePt}

theorem collide_five (ht : T.card ≤ 4) {a b c d e : LatticePt}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T) :
    a = b ∨ a = c ∨ a = d ∨ a = e ∨ b = c ∨ b = d ∨ b = e ∨
    c = d ∨ c = e ∨ d = e := by
  by_contra h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  have hsub : ({a,b,c,d,e} : Finset LatticePt) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard := (Finset.card_le_card hsub).trans ht
  simp [Finset.card_insert_of_not_mem, h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀] at hcard

/-- Find the two extreme parameters of a nonempty lattice line slice.
The neighboring points beyond both ends lie outside the support. -/
theorem line_ends (S : Finset LatticePt) (p : ℤ → LatticePt) (g : LatticePt → ℤ)
    (hpg : ∀ x, g (p x) = x) (hne : ∃ x, p x ∈ S) :
    ∃ i j : ℤ, p i ∈ S ∧ p j ∈ S ∧ i ≤ j ∧ p (i-1) ∉ S ∧ p (j+1) ∉ S := by
  let D := (S.image g).filter (fun x => p x ∈ S)
  have hd (x : ℤ) : x ∈ D ↔ p x ∈ S := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p x,h,hpg x⟩, h⟩
  obtain ⟨x,hx⟩ := hne
  have hD : D.Nonempty := ⟨x, (hd x).mpr hx⟩
  obtain ⟨i,hi,hl⟩ := D.exists_min_image id hD
  obtain ⟨j,hj,hr⟩ := D.exists_max_image id hD
  simp only [id_eq] at hl hr
  refine ⟨i,j,(hd i).mp hi,(hd j).mp hj,hl j hj,?_,?_⟩
  · intro h
    have h' := hl _ ((hd _).mpr h)
    omega
  · intro h
    have h' := hr _ ((hd _).mpr h)
    omega

/-- Six extreme coordinates constrain the original support. -/
def Slab (S : Finset LatticePt) (a A b B l h : ℤ) : Prop :=
  ∀ x y : ℤ, (x,y) ∈ S →
    a ≤ x ∧ x ≤ A ∧ b ≤ y ∧ y ≤ B ∧ l ≤ x+y ∧ x+y ≤ h

/-- Two forced nonzero values on each exposed line of the positive
triangle. Values on different lines can coincide only at a corner. -/
structure Rim (T : Finset LatticePt) (a A b B l h : ℤ) : Prop where
  vertical : ∃ y z : ℤ, (a,y) ∈ T ∧ (a,z) ∈ T ∧ y < z ∧
    b ≤ y ∧ z ≤ B+1 ∧ l ≤ a+y
  horizontal : ∃ x w : ℤ, (x,b) ∈ T ∧ (w,b) ∈ T ∧ x < w ∧
    a ≤ x ∧ w ≤ A+1 ∧ l ≤ x+b
  diagonal : ∃ s t : ℤ, (s,h+1-s) ∈ T ∧ (t,h+1-t) ∈ T ∧ s < t ∧
    a ≤ s ∧ t ≤ A+1 ∧ b ≤ h+1-t ∧ h+1-s ≤ B+1

variable {a A b B l h : ℤ}

theorem forced_rim (hp : Forced S T 1) (hs : Slab S a A b B l h)
    (hx : ∃ y, (a,y) ∈ S) (hy : ∃ x, (x,b) ∈ S)
    (hd : ∃ x, (x,h-x) ∈ S) : Rim T a A b B l h := by
  have left (y : ℤ) : (a-1,y) ∉ S := by
    intro e
    have he := hs _ _ e
    omega
  have below (x : ℤ) : (x,b-1) ∉ S := by
    intro e
    have he := hs _ _ e
    omega
  have above (x : ℤ) : (x,h+1-x) ∉ S := by
    intro e
    have he := hs _ _ e
    omega
  constructor
  · obtain ⟨i,j,hi,hj,hij,hl,hr⟩ := line_ends S (fun y => (a,y)) Prod.snd (fun _ => rfl) hx
    have ei := hs _ _ hi
    have ej := hs _ _ hj
    refine ⟨i,j+1,hp _ _ (Or.inl ⟨hi,left _,hl⟩),?_,by omega,by omega,by omega,by omega⟩
    exact hp _ _ (Or.inr (Or.inr ⟨hr,left _,by rw [show j+1-1 = j by omega]; exact hj⟩))
  · obtain ⟨i,j,hi,hj,hij,hl,hr⟩ := line_ends S (fun x => (x,b)) Prod.fst (fun _ => rfl) hy
    have ei := hs _ _ hi
    have ej := hs _ _ hj
    refine ⟨i,j+1,hp _ _ (Or.inl ⟨hi,hl,below _⟩),?_,by omega,by omega,by omega,by omega⟩
    exact hp _ _ (Or.inr (Or.inl ⟨hr,by rw [show j+1-1 = j by omega]; exact hj,below _⟩))
  · obtain ⟨i,j,hi,hj,hij,hl,hr⟩ :=
      line_ends S (fun x => (x,h-x)) Prod.fst (fun _ => rfl) hd
    have ei := hs _ _ hi
    have ej := hs _ _ hj
    refine ⟨i,j+1,?_,?_,by omega,by omega,by omega,by omega,by omega⟩
    · apply hp
      exact Or.inr (Or.inr ⟨above _, by rw [show h+1-i = h-(i-1) by omega]; exact hl,
        by rw [show h+1-i-1 = h-i by omega]; exact hi⟩)
    · apply hp
      exact Or.inr (Or.inl ⟨above _,
        by rw [show h+1-(j+1) = h-j by omega, show j+1-1 = j by omega]; exact hj,
        by rw [show h+1-(j+1)-1 = h-(j+1) by omega]; exact hr⟩)

theorem rim_corners (ht : T.card ≤ 4) (r : Rim T a A b B l h) :
    (l ≤ a+b ∨ h ≤ a+B) ∧ (l ≤ a+b ∨ h ≤ A+b) ∧ (h ≤ a+B ∨ h ≤ A+b) := by
  obtain ⟨y,z,hy,hz,hyz,hy₁,hz₁,hy₂⟩ := r.vertical
  obtain ⟨x,w,hx,hw,hxw,hx₁,hw₁,hx₂⟩ := r.horizontal
  obtain ⟨s,t,hs,ht',hst,hs₁,ht₁,ht₂,hs₂⟩ := r.diagonal
  refine ⟨?_, ?_, ?_⟩
  · have he := collide_five ht hy hz hx hw hs
    simp only [Prod.mk.injEq] at he
    omega
  · have he := collide_five ht hy hz hx hw ht'
    simp only [Prod.mk.injEq] at he
    omega
  · have he := collide_five ht hs ht' hy hz hw
    simp only [Prod.mk.injEq] at he
    omega

def reflected (S : Finset LatticePt) : Finset LatticePt :=
  S.image (fun p => (-p.1,-p.2))

theorem mem_reflected (x y : ℤ) : (x,y) ∈ reflected S ↔ (-x,-y) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,ha,he⟩ := Finset.mem_image.mp h
    change (-i,-j) = (x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa only [Int.neg_neg] using ha
  · intro h
    exact Finset.mem_image.mpr ⟨(-x,-y),h,by simp only [Int.neg_neg]⟩

theorem forced_reflected (hm : Forced S U (-1)) :
    Forced (reflected S) (reflected U) 1 := by
  intro x y he
  rw [mem_reflected]
  apply hm
  simp only [ExactlyOne, mem_reflected] at he
  rw [show -x - -1 = -(x-1) by omega, show -y - -1 = -(y-1) by omega]
  exact he

/-- If the original support lies along one of the three side directions,
one parallel line in the positive defect contains a translated copy of
the entire support. A different line contains at least two endpoints. -/
theorem small_on_line (ht : T.card ≤ 4) (hp : Forced S T 1)
    (hs : Slab S a A b B l h) (r : Rim T a A b B l h) (hc : a = A ∨ b = B ∨ l = h) :
    S.card ≤ 2 := by
  by_contra hn
  obtain ⟨⟨x,y⟩,⟨z,w⟩,⟨s,t⟩,hx,hz,hs',h₁,h₂,h₃⟩ :=
    Finset.two_lt_card_iff.mp (Nat.not_le.mp hn)
  simp only [ne_eq, Prod.mk.injEq] at h₁ h₂ h₃
  have ex := hs _ _ hx
  have ez := hs _ _ hz
  have es := hs _ _ hs'
  rcases hc with hc | hc | hc
  · have move (i j : ℤ) (hij : (i,j) ∈ S) : (i+1,j) ∈ T := by
      have ei := hs _ _ hij
      have out (k : ℤ) : (i+1,k) ∉ S := by
        intro e
        have he := hs _ _ e
        omega
      apply hp
      exact Or.inr (Or.inl ⟨out _,by rw [show i+1-1=i by omega]; exact hij,out _⟩)
    obtain ⟨i,j,hi,hj,hij,_⟩ := r.vertical
    have he := collide_five ht hi hj (move _ _ hx) (move _ _ hz) (move _ _ hs')
    simp only [Prod.mk.injEq] at he
    omega
  · have move (i j : ℤ) (hij : (i,j) ∈ S) : (i,j+1) ∈ T := by
      have ei := hs _ _ hij
      have out (k : ℤ) : (k,j+1) ∉ S := by
        intro e
        have he := hs _ _ e
        omega
      apply hp
      exact Or.inr (Or.inr ⟨out _,out _,by rw [show j+1-1=j by omega]; exact hij⟩)
    obtain ⟨i,j,hi,hj,hij,_⟩ := r.horizontal
    have he := collide_five ht hi hj (move _ _ hx) (move _ _ hz) (move _ _ hs')
    simp only [Prod.mk.injEq] at he
    omega
  · have move (i j : ℤ) (hij : (i,j) ∈ S) : (i,j) ∈ T := by
      have ei := hs _ _ hij
      apply hp
      refine Or.inl ⟨hij,?_,?_⟩ <;> intro e <;> have he := hs _ _ e <;> omega
    obtain ⟨i,j,hi,hj,hij,_⟩ := r.diagonal
    have he := collide_five ht hi hj (move _ _ hx) (move _ _ hz) (move _ _ hs')
    simp only [Prod.mk.injEq] at he
    omega

/-- Reflect the support to use the opposite triangle. The two sets of
corner constraints force one of the three widths to vanish. -/
theorem two_triangle_size (hs : S.Nonempty) (ht : T.card ≤ 4) (hu : U.card ≤ 4)
    (hp : Forced S T 1) (hm : Forced S U (-1)) : S.card ≤ 2 := by
  obtain ⟨⟨a,i⟩,hai,hxmin⟩ := S.exists_min_image Prod.fst hs
  obtain ⟨⟨A,j⟩,hAj,hxmax⟩ := S.exists_max_image Prod.fst hs
  obtain ⟨⟨k,b⟩,hkb,hymin⟩ := S.exists_min_image Prod.snd hs
  obtain ⟨⟨m,B⟩,hmB,hymax⟩ := S.exists_max_image Prod.snd hs
  obtain ⟨⟨s,t⟩,hst,hmin⟩ := S.exists_min_image (fun z => z.1+z.2) hs
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ := S.exists_max_image (fun z => z.1+z.2) hs
  have hbox : Slab S a A b B (s+t) (p+q) :=
    fun _ _ e => ⟨hxmin _ e,hxmax _ e,hymin _ e,hymax _ e,hmin _ e,hmax _ e⟩
  have r := forced_rim hp hbox ⟨i,hai⟩ ⟨k,hkb⟩
    ⟨p,by rw [show p+q-p=q by omega]; exact hpq⟩
  have hbox' : Slab (reflected S) (-A) (-a) (-B) (-b) (-(p+q)) (-(s+t)) := by
    intro x y he
    have hb := hbox _ _ ((mem_reflected _ _).mp he)
    omega
  have r' := forced_rim (forced_reflected hm) hbox'
    ⟨-j,by rw [mem_reflected,Int.neg_neg,Int.neg_neg]; exact hAj⟩
    ⟨-m,by rw [mem_reflected,Int.neg_neg,Int.neg_neg]; exact hmB⟩
    ⟨-s,by rw [mem_reflected,Int.neg_neg,show -(-(s+t) - -s) = t by omega]; exact hst⟩
  have corner := rim_corners ht r
  have hu' : (reflected U).card ≤ 4 := Finset.card_image_le.trans hu
  have reverse := rim_corners hu' r'
  have horder := hbox _ _ hai
  apply small_on_line ht hp hbox r
  omega

/-- Nonadjacent points of a two-point support would force disjoint
triples in the positive triangle field. Five of these suffice. -/
theorem forced_pair_adjacent {p q : LatticePt} (hpq : p ≠ q) (ht : T.card ≤ 4)
    (hp : Forced {p,q} T 1) : AreNeighbors p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  by_contra hn
  simp only [ne_eq, Prod.mk.injEq] at hpq
  unfold AreNeighbors at hn
  dsimp only at hn
  have h₁ : (x,y) ∈ T := by
    apply hp
    left
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_or, or_true, and_true, true_and]
    omega
  have h₂ : (x+1,y) ∈ T := by
    apply hp
    right
    left
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_or, or_true, and_true, true_and]
    omega
  have h₃ : (x,y+1) ∈ T := by
    apply hp
    right
    right
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_or, or_true, and_true, true_and]
    omega
  have h₄ : (z,w) ∈ T := by
    apply hp
    left
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_or, or_true, and_true, true_and]
    omega
  have h₅ : (z+1,w) ∈ T := by
    apply hp
    right
    left
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_or, or_true, and_true, true_and]
    omega
  have he := collide_five ht h₁ h₂ h₃ h₄ h₅
  simp only [Prod.mk.injEq] at he
  omega

/-- Geometric rigidity of finite supports. The conclusion requires no
sign assumption or bound on the magnitudes of the nonzero changes. -/
theorem defect_geometry (hs : 2 ≤ S.card) (ht : T.card ≤ 4) (hu : U.card ≤ 4)
    (hp : Forced S T 1) (hm : Forced S U (-1)) :
    ∃ p q, p ≠ q ∧ S = {p,q} ∧ AreNeighbors p q := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have he := le_antisymm (two_triangle_size hne ht hu hp hm) hs
  obtain ⟨p,q,hpq,hS⟩ := Finset.card_eq_two.mp he
  refine ⟨p,q,hpq,hS,forced_pair_adjacent hpq ht ?_⟩
  rw [← hS]
  exact hp

end FullRange
