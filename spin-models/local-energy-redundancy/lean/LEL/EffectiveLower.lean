import LEL.EffectiveUpper

/-!
# A matching exponential lower bound for arbitrary patches

A single support that changes orbit gives a small certificate: for each g
keep one site a of the support such that g(a) is absent from its translate.
Prescribe a as occupied and g(a)-v as unoccupied. All other sites are free.
This separates every positive support from every translated negative support.
-/
noncomputable section
namespace LEL
open Finset
open scoped Classical

variable {S : Patch} {G : Finset Sym} {v : Site}

theorem witness_sites (hd : distinguishes S G v) :
    ∃ P N : Patch, P ⊆ overlap S v ∧ Disjoint P N ∧
      P.card ≤ G.card ∧ N.card ≤ G.card ∧
        ∀ g ∈ G, ∃ p ∈ P, g p - v ∈ N := by
  obtain ⟨A,ha,he⟩ := hd
  have hh (g : ↥G) : ∃ a ∈ A, g.val a - v ∉ A := by
    by_contra! h
    apply he _ g.property
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,h a ha',sub_add_cancel _ _⟩
    · rw [card_image_of_injective _ g.val.injective]
      exact card_image_le
  choose a ha' hn using hh
  let P := univ.image a
  let N := univ.image (fun g : ↥G => g.val (a g) - v)
  have hpa : P ⊆ A := by
    intro x h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact ha' g
  refine ⟨P,N,hpa.trans ha,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    exact hn g (hpa hx)
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  · intro g hg
    exact ⟨_,mem_image.mpr ⟨⟨g,hg⟩,mem_univ _,rfl⟩,
      mem_image.mpr ⟨⟨g,hg⟩,mem_univ _,rfl⟩⟩

/-- A distinguishing witness of size at most |G| is enough. -/
theorem small_witness (hd : distinguishes S G v) :
    ∃ P : Patch, P ⊆ overlap S v ∧ P.card ≤ G.card ∧ ∀ g ∈ G, P.image g ≠ shift P v := by
  obtain ⟨P,N,hP,hdis,hp,_,hh⟩ := witness_sites hd
  refine ⟨P,hP,hp,?_⟩
  intro g hg he
  obtain ⟨p,ha,hb⟩ := hh g hg
  have hx : g p ∈ shift P v := he ▸ mem_image_of_mem g ha
  obtain ⟨q,hq,h⟩ := mem_image.mp hx
  rw [← h,add_sub_cancel_right] at hb
  exact disjoint_left.mp hdis hq hb

theorem effective_families (hd : distinguishes S G v) :
    ∃ F : Finset Patch, 2^((overlap S v).card - 2*G.card) ≤ F.card ∧
      (∀ A ∈ F, A ⊆ overlap S v) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ g ∈ G, A.image g ≠ shift B v := by
  obtain ⟨P,N,hP,hdis,hp,hn,hh⟩ := witness_sites hd
  let L := overlap S v \ (P ∪ N)
  let F := L.powerset.image (fun X => P ∪ X)
  have hx (X : Patch) (h : X ∈ L.powerset) (x : Site) (h' : x ∈ X) :
      x ∈ overlap S v ∧ x ∉ P ∪ N := mem_sdiff.mp ((mem_powerset.mp h) h')
  have strip (X : Patch) (h : X ∈ L.powerset) : (P ∪ X) \ P = X := by
    ext x
    rw [mem_sdiff,mem_union]
    constructor
    · exact fun he => he.1.resolve_left he.2
    · intro he
      exact ⟨Or.inr he,fun hm => (hx X h x he).2 (mem_union_left _ hm)⟩
  refine ⟨F,?_,?_,?_⟩
  · have hsz : (P ∪ N).card ≤ 2*G.card := by
      have := card_union_le P N
      omega
    unfold F
    rw [card_image_of_injOn,card_powerset]
    · exact Nat.pow_le_pow_right (by decide)
        ((Nat.sub_le_sub_left hsz _).trans (le_card_sdiff _ _))
    · intro X hX Y hY e
      exact (strip X hX).symm.trans ((congrArg (fun t : Patch => t \ P) e).trans (strip Y hY))
  · intro A hA
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    exact union_subset hP (fun x h => (hx X hX x h).1)
  · intro A hA B hB g hg e
    obtain ⟨X,_,rfl⟩ := mem_image.mp hA
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hB
    obtain ⟨p,ha,hb⟩ := hh g hg
    have he : g p ∈ shift (P ∪ Y) v := by
      rw [← e]
      exact mem_image_of_mem _ (mem_union_left _ ha)
    obtain ⟨q,hq,h⟩ := mem_image.mp he
    rw [← h,add_sub_cancel_right] at hb
    rcases mem_union.mp hq with ho|ho
    · exact disjoint_left.mp hdis ho hb
    · exact (hx Y hY q ho).2 (mem_union_right _ hb)

theorem lower_witness (H : PointGroup S G) (hd : distinguishes S G v) :
    2^((overlap S v).card - 2*G.card) ≤ dimD S G * G.card := by
  obtain ⟨F,hc,hf,sep⟩ := effective_families hd
  let keys := F.image (orbitOf G)
  have hk : F.card ≤ keys.card * G.card := by
    have sub : F ⊆ keys.biUnion id :=
      fun A ha => mem_biUnion.mpr ⟨_,mem_image_of_mem (orbitOf G) ha,H.self_mem A⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ keys, G.card := by
        apply sum_le_sum
        intro R hR
        obtain ⟨A,_,rfl⟩ := mem_image.mp hR
        exact card_image_le (s := G) (f := fun g : Sym => A.image g)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have reps (R : ↥keys) : ∃ A B : Pattern S, A.val ∈ F ∧ B.val = shift A.val v ∧
      orbitOf G A.val = R.val := by
    obtain ⟨A,hA,he⟩ := mem_image.mp R.property
    have h1 : A ⊆ S := (hf _ hA).trans (filter_subset _ _)
    have h2 : shift A v ⊆ S := by
      intro y hy
      obtain ⟨x,h,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (hf _ hA h)).2
    exact ⟨⟨_,mem_powerset.mpr h1⟩,⟨_,mem_powerset.mpr h2⟩,hA,rfl,he⟩
  choose A B ha hb he using reps
  have hi := dimD_ge_separated H keys A B he (fun i => ⟨v,(hb i).symm⟩) (by
    intro i j g hg
    rw [hb j]
    exact sep _ (ha i) _ (ha j) _ hg)
  exact hc.trans (hk.trans (Nat.mul_le_mul_right _ hi))

theorem lower_effective (H : PointGroup S G) :
    2^(maxOverlap S G - 2*G.card) ≤ (dimD S G + 1) * G.card := by
  by_cases hn : (goodDirs S G).Nonempty
  · obtain ⟨v,hv,he⟩ := exists_mem_eq_sup _ hn (fun x => (overlap S x).card)
    unfold maxOverlap
    rw [he]
    exact (lower_witness H (mem_filter.mp hv).2).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have hg : 0 < G.card := card_pos.mpr ⟨_,H.one⟩
    simp only [maxOverlap,not_nonempty_iff_eq_empty.mp hn,sup_empty,Nat.bot_eq_zero,
      Nat.zero_sub,pow_zero]
    exact Nat.mul_pos (Nat.succ_pos _) hg

theorem positive_iff_good (H : PointGroup S G) :
    0 < dimD S G ↔ (goodDirs S G).Nonempty := by
  constructor
  · intro h
    by_contra hn
    have e : eligible S G = ∅ := by simp [eligible,not_nonempty_iff_eq_empty.mp hn]
    have hz : ∀ f : delta S G, f = 0 := by
      intro f
      apply Subtype.ext
      apply (expansion S).symm.injective
      funext A
      change (expansion S).symm f.val A = (expansion S).symm 0 A
      rw [map_zero,Pi.zero_apply]
      exact zero_ineligible H ((invariant_expand_iff H.stable _).mp (by
        rw [expand_coeff]; exact f.property.1)) (coeff_balanced f) A (by simp [e])
    haveI : Subsingleton (delta S G) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact h.ne' (Module.finrank_zero_of_subsingleton : dimD S G = 0)
  · rintro ⟨v,hv⟩
    have := lower_witness H (mem_filter.mp hv).2
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) this)

end LEL
