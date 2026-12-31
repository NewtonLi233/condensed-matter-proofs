import FlatBand.Basic

namespace FlatBand

variable {n : ℕ}

/-- A set of integer marks whose nonzero ordered differences do not repeat. -/
def Ruler (p : Fin n → ℤ) : Prop :=
  Function.Injective p ∧ ∀ i j k l, i ≠ j → k ≠ l →
    p i - p j = p k - p l → i = k ∧ j = l

/-- No repeated displacement between the two types. -/
def Mixed (p q : Fin n → ℤ) : Prop :=
  ∀ i j k l, p i - q j = p k - q l → i = k ∧ j = l

def inside (p : Fin n → ℤ) : Finset ℤ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)).image
    (fun ij => p ij.1 - p ij.2)

def between (p q : Fin n → ℤ) : Finset ℤ :=
  Finset.univ.image (fun ij : Fin n × Fin n => p ij.1 - q ij.2)

structure Marks (n : ℕ) where
  p : Fin n → ℤ
  q : Fin n → ℤ
  hp : Ruler p
  hq : Ruler q
  hc : Mixed p q
  step : 1 ∈ inside p
  bridge : 0 ∈ between p q

/-- The finite displacement sets of the AA, BB, and AB hoppings.
The BA hoppings are by definition the negatives of the AB ones. -/
structure Cell where
  a : Finset ℤ
  b : Finset ℤ
  c : Finset ℤ

def Marks.cell (M : Marks n) : Cell := ⟨inside M.p, inside M.q, between M.p M.q⟩

abbrev Vertex := ℤ × Bool

def Cell.adj (G : Cell) (v w : Vertex) : Prop :=
  match v.2, w.2 with
  | false, false => w.1 - v.1 ∈ G.a
  | true, true => w.1 - v.1 ∈ G.b
  | false, true => w.1 - v.1 ∈ G.c
  | true, false => v.1 - w.1 ∈ G.c

def shift (t : ℤ) (v : Vertex) : Vertex := (v.1 + t, v.2)

/-- Each edge is a proposition with unit weight. Finiteness of the three
displacement sets enforces finite range. -/
structure Valid (G : Cell) : Prop where
  zeroA : 0 ∉ G.a
  zeroB : 0 ∉ G.b
  revA : ∀ k : ℤ, k ∈ G.a ↔ -k ∈ G.a
  revB : ∀ k : ℤ, k ∈ G.b ↔ -k ∈ G.b
  loopless : ∀ v, ¬ G.adj v v
  undirected : ∀ v w, G.adj v w ↔ G.adj w v
  periodic : ∀ t v w, G.adj (shift t v) (shift t w) ↔ G.adj v w
  connected : ∀ v w, Relation.ReflTransGen G.adj v w

theorem mem_inside (p : Fin n → ℤ) (d : ℤ) :
    d ∈ inside p ↔ ∃ i j, i ≠ j ∧ p i - p j = d := by
  simp [inside, Finset.mem_image, Prod.exists]

theorem mem_between (p q : Fin n → ℤ) (d : ℤ) :
    d ∈ between p q ↔ ∃ i j, p i - q j = d := by
  simp [between, Finset.mem_image, Prod.exists]

theorem inside_zero {p : Fin n → ℤ} (hp : Ruler p) : 0 ∉ inside p := by
  intro h
  obtain ⟨i, j, hij, he⟩ := (mem_inside p _).mp h
  exact hij (hp.1 (sub_eq_zero.mp he))

theorem inside_rev (p : Fin n → ℤ) (k : ℤ) : k ∈ inside p ↔ -k ∈ inside p := by
  rw [mem_inside, mem_inside]
  constructor
  · rintro ⟨i,j,hij,he⟩
    exact ⟨j,i,Ne.symm hij,by omega⟩
  · rintro ⟨i,j,hij,he⟩
    exact ⟨j,i,Ne.symm hij,by omega⟩

theorem cell_connected (G : Cell) (step : 1 ∈ G.a) (back : -1 ∈ G.a) (bridge : 0 ∈ G.c) :
    ∀ v w, Relation.ReflTransGen G.adj v w := by
  have along (i d : ℤ) : Relation.ReflTransGen G.adj (i,false) (i+d,false) := by
    induction d using Int.induction_on with
    | hz => rw [add_zero]
    | hp t ih =>
      apply ih.tail
      change i + ((t : ℤ) + 1) - (i + t) ∈ G.a
      convert step using 1
      omega
    | hn t ih =>
      apply ih.tail
      change i + (-(t : ℤ) - 1) - (i + - (t : ℤ)) ∈ G.a
      convert back using 1
      omega
  rintro ⟨i,u⟩ ⟨j,v⟩
  have start : Relation.ReflTransGen G.adj (i,u) (i,false) := by
    cases u
    · exact .refl
    · exact .single (by simpa [Cell.adj] using bridge)
  have finish : Relation.ReflTransGen G.adj (j,false) (j,v) := by
    cases v
    · exact .refl
    · exact .single (by simpa [Cell.adj] using bridge)
  have main := along i (j - i)
  rw [show i + (j - i) = j by omega] at main
  exact (start.trans main).trans finish

theorem valid_cell (M : Marks n) : Valid M.cell := by
  have ha := inside_zero M.hp
  have hb := inside_zero M.hq
  refine ⟨ha, hb, inside_rev M.p, inside_rev M.q, ?_, ?_, ?_,
    cell_connected M.cell M.step ((inside_rev M.p 1).mp M.step) M.bridge⟩
  · rintro ⟨x,t⟩
    cases t <;> simp [Cell.adj, Marks.cell, ha, hb]
  · rintro ⟨x,t⟩ ⟨y,u⟩
    cases t <;> cases u <;> simp [Cell.adj, Marks.cell]
    · simpa only [neg_sub] using inside_rev M.p (y - x)
    · simpa only [neg_sub] using inside_rev M.q (y - x)
  · rintro d ⟨x,t⟩ ⟨y,u⟩
    cases t <;> cases u <;> simp [Cell.adj, shift]

end FlatBand
