import LEL.Actions
import LEL.Upper

/-!
# Many independent gauge directions from a single overlap

For every subset of the overlap containing the origin but missing -v, move its
monomial by v and average the difference over the point group. Distinct orbits
are separated by reading coefficients supported at the origin.
-/
noncomputable section
namespace LEL
open Finset Module
open scoped Classical

variable {S : Patch} {G : Finset Sym}

def orbitOf (G : Finset Sym) (A : Patch) : Finset Patch := G.image (fun g : Sym => A.image g)

theorem PointGroup.orbit_eq (H : PointGroup S G) (g : ↥G) (A : Patch) :
    orbitOf G (A.image g.val) = orbitOf G A := by
  apply eq_of_subset_of_card_le
  · intro B h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_, H.mul _ g.property _ hk, by rw [image_image]; rfl⟩
  · apply card_le_card
    intro B h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl⟩ := (H.left g).surjective ⟨k,hk⟩
    have he : g.val.trans l.val = k := congrArg Subtype.val hl
    refine mem_image.mpr ⟨_,l.property,?_⟩
    rw [← he, image_image]
    rfl

theorem PointGroup.self_mem (H : PointGroup S G) (A : Patch) : A ∈ orbitOf G A := by
  exact mem_image.mpr ⟨_,H.one, by simp⟩

def cores (S : Patch) (v : Site) : Finset Patch :=
  (((overlap S v).erase 0).erase (-v)).powerset.image (insert (0 : Site))

theorem cores_card (S : Patch) (v : Site) :
    2 ^ ((overlap S v).card - 2) ≤ (cores S v).card := by
  unfold cores
  rw [card_image_of_injOn, card_powerset]
  · apply Nat.pow_le_pow_right (by decide)
    change (overlap S v).card - (1 + 1) ≤ _
    rw [← Nat.sub_sub]
    exact le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (a := 0)) 1)
      pred_card_le_card_erase
  · intro A ha B hb he
    have h0 (X : Patch) (hx : X ∈ (((overlap S v).erase 0).erase (-v)).powerset) :
        (0 : Site) ∉ X := by
      intro h
      exact (mem_erase.mp (mem_erase.mp ((mem_powerset.mp hx) h)).2).1 rfl
    have h1 := congrArg (fun t : Patch => t.erase 0) he
    simpa only [erase_insert (h0 A ha), erase_insert (h0 B hb)] using h1

def marked (S : Patch) (G : Finset Sym) (v : Site) : Finset (Finset Patch) :=
  (cores S v).image (orbitOf G)

theorem marked_card (H : PointGroup S G) (v : Site) :
    2 ^ ((overlap S v).card - 2) ≤ (marked S G v).card * G.card := by
  have hsub : cores S v ⊆ (marked S G v).biUnion id := by
    intro A ha
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (orbitOf G) ha,H.self_mem A⟩
  refine (cores_card S v).trans ((card_le_card hsub).trans (card_biUnion_le.trans ?_))
  calc
    _ ≤ ∑ _R ∈ marked S G v, G.card := by
      apply sum_le_sum
      intro R h
      obtain ⟨A,_,rfl⟩ := mem_image.mp h
      exact card_image_le (s := G) (f := fun g : Sym => A.image g)
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem marked_pair {v : Site} (h0 : (0 : Site) ∈ S) (hv : v ∈ S) (hn : v ≠ 0)
    (R : ↥(marked S G v)) :
    ∃ A B : Pattern S, orbitOf G A.val = R.val ∧ Translates A.val B.val ∧
      (0 : Site) ∈ A.val ∧ (0 : Site) ∉ B.val := by
  obtain ⟨A,ha,he⟩ := mem_image.mp R.property
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  have hsub : insert (0 : Site) X ⊆ overlap S v := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact mem_filter.mpr ⟨h0, by simpa only [zero_add]⟩
    · exact (mem_erase.mp (mem_erase.mp ((mem_powerset.mp hx) h)).2).2
  have ha : insert (0 : Site) X ⊆ S := hsub.trans (filter_subset _ _)
  have hb : shift (insert 0 X) v ⊆ S := by
    intro y hy
    obtain ⟨x,h,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hsub h)).2
  refine ⟨⟨_,mem_powerset.mpr ha⟩,⟨_,mem_powerset.mpr hb⟩,he,⟨v,rfl⟩,mem_insert_self ..,?_⟩
  intro h
  obtain ⟨p,hp,eq⟩ := mem_image.mp h
  rcases mem_insert.mp hp with rfl|hp'
  · exact hn (by simpa using eq)
  · exact (mem_erase.mp ((mem_powerset.mp hx) hp')).1 (eq_neg_of_add_eq_zero_left eq)

def pair (A B : Pattern S) : Land S :=
  fun X => (if X = A then 1 else 0) - (if X = B then 1 else 0)

theorem pair_balanced {A B : Pattern S} (ht : Translates A.val B.val) :
    balanced (pair A B) := by
  intro X
  have he : Translates A.val X.val ↔ Translates B.val X.val :=
    ⟨fun h => ht.symm.trans h,fun h => ht.trans h⟩
  have swap (Y : Pattern S) (Z : Pattern S) :
      (if Translates Y.val X.val then if Y = Z then (1 : ℝ) else 0 else 0) =
      (if Y = Z then if Translates Z.val X.val then (1 : ℝ) else 0 else 0) := by
    by_cases e : Y = Z
    · subst Y; simp
    · simp [e]
  have distribute (Y : Pattern S) (a b : ℝ) :
      (if Translates Y.val X.val then a-b else 0) =
      (if Translates Y.val X.val then a else 0) - (if Translates Y.val X.val then b else 0) := by
    split <;> simp
  simp only [pair,distribute,swap,sum_sub_distrib]
  simp [he]

def moved (H : PointGroup S G) {A B : Pattern S} (ht : Translates A.val B.val) :
    delta S G :=
  ⟨expand S (symSum H.stable (pair A B)),
   (mem_delta_expand H.stable _).mpr
     ⟨invariant_symSum H _,balanced_symSum H.stable (pair_balanced ht)⟩⟩

def readCoeff (S : Patch) (G : Finset Sym) (A : Pattern S) : delta S G →ₗ[ℝ] ℝ where
  toFun f := (expansion S).symm f.val A
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem read_moved (H : PointGroup S G) {A B : Pattern S} (ht : Translates A.val B.val)
    {X : Pattern S} (hx : ∀ g ∈ G, X.val.image g ≠ B.val) :
    readCoeff S G X (moved H ht) = ∑ g : ↥G, if H.stable.perm g X = A then 1 else 0 := by
  change (expansion S).symm (expansion S (symSum H.stable (pair A B))) X = _
  rw [LinearEquiv.symm_apply_apply, symSum_apply]
  apply sum_congr rfl
  intro g _
  have e : H.stable.perm g X ≠ B :=
    fun he => hx g.val g.property (congrArg Subtype.val he)
  simp only [pair, if_neg e,sub_zero]

theorem dimD_ge_separated (H : PointGroup S G) (keys : Finset (Finset Patch))
    (A B : ↥keys → Pattern S)
    (he : ∀ i, orbitOf G (A i).val = i.val)
    (ht : ∀ i, Translates (A i).val (B i).val)
    (sep : ∀ i j, ∀ g ∈ G, (A i).val.image g ≠ (B j).val) :
    keys.card ≤ dimD S G := by
  let w := fun i : ↥keys => moved H (ht i)
  have lin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hz := congrArg (readCoeff S G (A i)) ha
    rw [map_sum,map_zero] at hz
    simp only [map_smul, smul_eq_mul, w, fun j => read_moved H (ht j) (X := A i) (sep i j)] at hz
    rw [sum_eq_single i] at hz
    · have hp : (0 : ℝ) < ∑ g : ↥G, if H.stable.perm g (A i) = A i then (1 : ℝ) else 0 := by
        apply sum_pos'
        · intro g _
          split <;> simp
        · refine ⟨⟨_,H.one⟩,mem_univ _,?_⟩
          have ei : H.stable.perm ⟨_,H.one⟩ (A i) = A i := by
            apply Subtype.ext
            rw [Stable.perm_val]
            simp
          rw [if_pos ei]
          exact zero_lt_one
      exact (mul_eq_zero.mp hz).resolve_right hp.ne'
    · intro j _ hne
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro g _
      apply if_neg
      intro e
      apply hne
      apply Subtype.ext
      rw [← he j,← he i,← e,Stable.perm_val,H.orbit_eq g]
    · simp
  simpa only [Fintype.card_coe] using lin.fintype_card_le_finrank

theorem dimD_ge_witnesses (H : PointGroup S G) (p : Site) (keys : Finset (Finset Patch))
    (hw : ∀ R : ↥keys, ∃ A B : Pattern S, orbitOf G A.val = R.val ∧
      Translates A.val B.val ∧ p ∈ A.val ∧ ∀ g ∈ G, g p ∉ B.val) :
    keys.card ≤ dimD S G := by
  choose A B he ht hA hB using hw
  apply dimD_ge_separated H keys A B he ht
  intro i j g hg eq
  apply hB j g hg
  rw [← eq]
  exact mem_image_of_mem _ (hA i)

theorem dimD_ge_marked (H : PointGroup S G) {v : Site} (h0 : (0 : Site) ∈ S)
    (hv : v ∈ S) (hn : v ≠ 0) : (marked S G v).card ≤ dimD S G := by
  apply dimD_ge_witnesses H 0
  intro R
  obtain ⟨A,B,he,ht,ha,hb⟩ := marked_pair h0 hv hn R
  exact ⟨A,B,he,ht,ha,fun g _ => by rw [map_zero]; exact hb⟩

theorem dimD_ge_overlap (H : PointGroup S G) {v : Site} (h0 : (0 : Site) ∈ S)
    (hv : v ∈ S) (hn : v ≠ 0) :
    2 ^ ((overlap S v).card - 2) ≤ dimD S G * G.card :=
  (marked_card H v).trans (Nat.mul_le_mul_right _ (dimD_ge_marked H h0 hv hn))

end LEL
