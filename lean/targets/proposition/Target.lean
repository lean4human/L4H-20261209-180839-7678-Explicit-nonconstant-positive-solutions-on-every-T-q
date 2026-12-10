import Mathlib

/-- `c_i = ∑_{j ∼ i} ℓ_{ij}^{-1}` (note.tex, eq:definitions). -/
noncomputable def treeC {V : Type} (G : SimpleGraph V) (ℓ : V → V → ℝ) (i : V) : ℝ :=
  ∑ᶠ j ∈ G.neighborSet i, (ℓ i j)⁻¹

/-- `d_i = ∑_{j ∼ i} ℓ_{ij}^{-2}` (note.tex, eq:definitions). -/
noncomputable def treeD {V : Type} (G : SimpleGraph V) (ℓ : V → V → ℝ) (i : V) : ℝ :=
  ∑ᶠ j ∈ G.neighborSet i, ((ℓ i j) ^ 2)⁻¹

/-- `R_i = c_i / d_i` (note.tex, eq:definitions). -/
noncomputable def treeR {V : Type} (G : SimpleGraph V) (ℓ : V → V → ℝ) (i : V) : ℝ :=
  treeC G ℓ i / treeD G ℓ i

/-- Edge residual `E_{ij} = (R_i^2 + R_j^2)/ℓ_{ij} - R_i - R_j` (note.tex, eq:motion). -/
noncomputable def treeResidual {V : Type} (G : SimpleGraph V) (ℓ : V → V → ℝ) (i j : V) : ℝ :=
  (treeR G ℓ i ^ 2 + treeR G ℓ j ^ 2) / ℓ i j - treeR G ℓ i - treeR G ℓ j

/-- Positive symmetric edge lengths solving eq:motion on every edge. -/
def IsPosSolution {V : Type} (G : SimpleGraph V) (ℓ : V → V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → 0 < ℓ i j) ∧ (∀ i j, G.Adj i j → ℓ i j = ℓ j i) ∧
    ∀ i j, G.Adj i j → treeResidual G ℓ i j = 0

/-- `G` is a realization of `T_q` (the `(q+1)`-regular tree) when `k = q+1`. -/
def IsRegTree {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsTree ∧ ∀ v, (G.neighborSet v).ncard = k

/-- Vertices of the construction in the proof of Theorem `thm:family`:
spine vertices `v_n` (`n ∈ ℤ`), and branch vertices indexed by the spine index `n`,
the branch number `k ∈ {0,…,q-2}` (there are `q-1` branches) and a finite word over
`{1,…,q}` (the empty word is the branch root, joined to `v_n`). -/
inductive SpineVert (q : ℕ) : Type
  | spine : ℤ → SpineVert q
  | branch : ℤ → Fin (q - 1) → List (Fin q) → SpineVert q

/-- Generating relation: `v_n v_{n+1}`; `v_n` to each branch root at `n`;
a word to each of its one-letter extensions (extension at the front, an isomorphic
labelling of the `q`-ary tree). -/
def spineRel (q : ℕ) : SpineVert q → SpineVert q → Prop
  | .spine n, .spine m => m = n + 1
  | .spine n, .branch m _ w => m = n ∧ w = []
  | .branch n k w, .branch m k' w' => m = n ∧ k' = k ∧ ∃ x : Fin q, w' = x :: w
  | _, _ => False

/-- The graph of the construction (symmetrization of `spineRel`). -/
def spineGraph (q : ℕ) : SimpleGraph (SpineVert q) := SimpleGraph.fromRel (spineRel q)

/-- Lengths of Theorem `thm:family`: `s_n = t r^n`, `a = (r^2+1)/(r+1)`;
spine edge `v_n v_{n+1}` has length `a s_n`; every branch edge at `n`, including the
attachment edge, has length `s_n`. -/
noncomputable def spineLen (q : ℕ) (t r : ℝ) : SpineVert q → SpineVert q → ℝ
  | .spine n, .spine m => (r ^ 2 + 1) / (r + 1) * (t * r ^ (min n m))
  | .spine _, .branch m _ _ => t * r ^ m
  | .branch m _ _, _ => t * r ^ m

def wishpool_target_prop : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (t r : ℝ), 0 < t → 0 < r → r ≠ 1 →
    IsRegTree (spineGraph q) (q + 1) ∧
    IsPosSolution (spineGraph q) (spineLen q t r) ∧
    (∀ n : ℤ, spineLen q t r (.spine n) (.spine (n + 1)) = (r ^ 2 + 1) / (r + 1) * (t * r ^ n)) ∧
    (∀ (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)),
      spineLen q t r (.spine n) (.branch n k w) = t * r ^ n ∧
      ∀ x : Fin q, spineLen q t r (.branch n k (x :: w)) (.branch n k w) = t * r ^ n) ∧
    (∀ n : ℤ, treeR (spineGraph q) (spineLen q t r) (.spine n) = t * r ^ n) ∧
    (∀ (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)),
      treeR (spineGraph q) (spineLen q t r) (.branch n k w) = t * r ^ n) ∧
    (∃ i j i' j', (spineGraph q).Adj i j ∧ (spineGraph q).Adj i' j' ∧
      spineLen q t r i j ≠ spineLen q t r i' j')
