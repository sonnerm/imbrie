import imbrie.QPBXEncFChk
import imbrie.QPBXLabRunCex
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QPEncL1Term · the terminal-life family: definitions, nonvanishing, labelling

Round 1 of `QA_ROADMAP.md`, item 2 (truth check of `QPBXEncGRun.EncMassR2Stmt`); log
`QP_ENCL1_log.md`. No existing file is edited.

**The family** `tR n k cL X` on `n + 3` sites (`k + 1 ≤ n`): a root shell (window: all sites, fresh)
whose principal is a word with an opaque seed and `k` colleagues `P_0, …, P_{k-1}`. Each `P_i` is a
shell labelled on all sites (not fresh, not terminal) whose principal is

  `conj (T_i) (terminal shell on the single site 1, over an opaque leaf)`.

The label pair of `P_i` is `(w_{i+1}, w_i)`; consecutive `w` differ on the two END sites `0` and
`n + 2` (and on a marker site that makes them pairwise distinct). The leaf is the matrix unit
`E_{a b}` with `a = 0`, `b = e_{cL}`; `T_i = E_{w_{i+1} a} + E_{w_i b} + X` maps the leaf's change
at one site to the change `w_{i+1} ⊕ w_i`, which contains the two end sites (`X`: an extra
summand that does not enter the value, used to enlarge `ndS T_i`).

Run reading (shape only): `T_i` is a rotation at a clock in the life of the TERMINAL shell under
`P_i`; the cell it rotates contains the window of `P_i`. `liveMassR` pays nothing for the life of a
terminal shell, `termMassF` pays its one-site window.

Proved here: the value of every level as a combination of matrix units (`lEvalC_tT`,
`lEvalC_tP`, `lEvalC_tW`), `lEvalC_tR_ne` (the term is nonvanishing). That `tR` is a labelling of
`eR` under `stdPlanC` is NOT proved in Lean (by inspection: every shell principal slot is labelled
on `σ.S`, every other slot is unlabelled, all labels vanish off their slot). The windows and masses
are in `QPEncL1TermWin`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXM QPBXW QPBXT QPBXTC CLEx QPBXLabRun

namespace QPEncL1

/-! ## 1. Compressions and shells of matrix units -/

section Alg
variable {L : ℕ}

theorem cmp_apply (S : Finset (Fin L)) (z z' : Config L) (X : Op L) (u v : Config L) :
    cmp S z z' X u v =
      (if Agree S z u then 1 else 0) * X u v * (if Agree S z' v then 1 else 0) := by
  simp [QPBXW.cmp, QPBXW.proj, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem cmp_empty (z z' : Config L) (X : Op L) : cmp (∅ : Finset (Fin L)) z z' X = X := by
  ext u v
  rw [cmp_apply]
  simp [Agree]

theorem agree_univ (z u : Config L) : Agree (Finset.univ : Finset (Fin L)) z u ↔ u = z := by
  constructor
  · intro h; funext x; exact h x (Finset.mem_univ x)
  · rintro rfl x _; rfl

/-- A compression on all sites keeps one entry. -/
theorem cmp_univ (z z' : Config L) (X : Op L) :
    cmp (Finset.univ : Finset (Fin L)) z z' X = X z z' • Matrix.single z z' (1 : ℂ) := by
  ext u v
  rw [cmp_apply, Matrix.smul_apply, Matrix.single_apply]
  by_cases h : z = u ∧ z' = v
  · obtain ⟨rfl, rfl⟩ := h
    simp [agree_univ]
  · simp only [h, ↓reduceIte, smul_zero]
    by_cases hu : u = z
    · have hv : v ≠ z' := fun hv => h ⟨hu.symm, hv.symm⟩
      simp [agree_univ, hv]
    · simp [agree_univ, hu]

/-- A compression keeps a matrix unit whose two configurations carry its labels. -/
theorem cmp_single (S : Finset (Fin L)) (z z' a b : Config L) (ha : Agree S z a)
    (hb : Agree S z' b) : cmp S z z' (Matrix.single a b (1 : ℂ)) = Matrix.single a b 1 := by
  ext u v
  rw [cmp_apply, Matrix.single_apply]
  by_cases h : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h
    simp [ha, hb]
  · simp [h]

/-- **A shell without connectors, with unit kernel and coefficient, is the antisymmetric part of
its compressed principal.** -/
theorem shell0_eval (σ : SInfo L) (S : Finset (Fin L)) (z z' : Config L) (a0 : CLEx L) :
    lEvalC (.shell σ 1 QPBXEncFChk.κ1 S z z' a0 0 (fun k => k.elim0) (fun k => k.elim0)
        (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)) =
      (1 / 2 : ℂ) • (cmp S z z' (lEvalC a0) - Matrix.conjTranspose (cmp S z z' (lEvalC a0))) := by
  ext u v
  simp only [lEvalC, QPBXMono.shellHom, AddMonoidHom.mk'_apply, PX.antisym, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, QPBXEncFChk.κ1]
  simp

theorem lEvalC_leaf (X : Op L) : lEvalC (.opq (.leaf .start X) : CLEx L) = X := by
  simp [lEvalC, CEx.ceval, CEx.toT, QPBXEncFChk.teval_leaf]

theorem G_succ {m : ℕ} (x : Op L) (φ : Fin (m + 1) → Op L) :
    QPBXMono.G x φ = QPBXMono.G (PX.comm (φ 0) x) (fun i => φ i.succ) := by
  simp only [QPBXMono.G, List.ofFn_succ, List.foldl_cons]

theorem G_smul : ∀ {m : ℕ} (c : ℂ) (x : Op L) (φ : Fin m → Op L),
    QPBXMono.G (c • x) φ = c • QPBXMono.G x φ
  | 0, c, x, φ => by simp [QPBXMono.G]
  | m + 1, c, x, φ => by
      rw [G_succ, G_succ]
      have : PX.comm (φ 0) (c • x) = c • PX.comm (φ 0) x := by
        unfold PX.comm
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [this]
      exact G_smul c _ _

/-- **A chain of antisymmetrised matrix units folds to one matrix unit.** -/
theorem G_chain (c : ℂ) (wS : Config L) : ∀ (k : ℕ) (w : ℕ → Config L),
    (∀ i j, i < j → j ≤ k → w i ≠ w j) → (∀ i, i ≤ k → wS ≠ w i) →
    QPBXMono.G (Matrix.single (w 0) wS (1 : ℂ))
        (fun i : Fin k => c • (Matrix.single (w (i.val + 1)) (w i.val) (1 : ℂ) -
          Matrix.single (w i.val) (w (i.val + 1)) 1)) =
      c ^ k • Matrix.single (w k) wS (1 : ℂ)
  | 0, w, _, _ => by simp [QPBXMono.G]
  | k + 1, w, hw, hS => by
      rw [G_succ]
      have h01 : w 0 ≠ w 1 := hw 0 1 (by omega) (by omega)
      have hS0 : wS ≠ w 0 := hS 0 (by omega)
      have hS1 : wS ≠ w 1 := hS 1 (by omega)
      have hc : PX.comm (c • (Matrix.single (w ((0 : Fin (k + 1)).val + 1))
            (w (0 : Fin (k + 1)).val) (1 : ℂ) -
          Matrix.single (w (0 : Fin (k + 1)).val) (w ((0 : Fin (k + 1)).val + 1)) 1))
          (Matrix.single (w 0) wS (1 : ℂ)) = c • Matrix.single (w 1) wS (1 : ℂ) := by
        unfold PX.comm
        simp only [Fin.val_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.single_mul_single_same, mul_one,
          Matrix.single_mul_single_of_ne _ _ _ _ h01.symm, Matrix.single_mul_single_of_ne _ _ _ _ hS1,
          Matrix.single_mul_single_of_ne _ _ _ _ hS0, sub_zero, smul_zero]
      rw [hc, G_smul]
      have ih := G_chain c wS k (fun i => w (i + 1))
        (fun i j hij hj => hw (i + 1) (j + 1) (by omega) (by omega))
        (fun i hi => hS (i + 1) (by omega))
      simp only [Fin.val_succ]
      rw [ih, smul_smul, pow_succ]
      congr 1
      ring

end Alg

/-! ## 2. The configurations -/

section Cfg
variable (n : ℕ)

/-- The site `1` (the window of every terminal shell). -/
def s1 : Fin (n + 3) := ⟨1, by omega⟩

/-- **The label chain**: `w_i` is `1` on the two end sites iff `i` is odd, and on the marker
sites `3, …, 2 + i`. -/
def wC (i : ℕ) : Config (n + 3) :=
  fun s => if (s ∈ P0 n ∧ i % 2 = 1) ∨ (3 ≤ s.val ∧ s.val < 3 + i) then 1 else 0

/-- The right configuration of the seed. -/
def wS : Config (n + 3) := fun s => if s = s1 n then 1 else 0

/-- The indicator of one site. -/
def eC (x : Fin (n + 3)) : Config (n + 3) := fun s => if s = x then 1 else 0

theorem mem_P0 (s : Fin (n + 3)) : s ∈ P0 n ↔ s.val = 0 ∨ s.val = n + 2 := by
  simp only [P0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]

/-- On the end sites `w_i` is the parity of `i`. -/
theorem wC_far (i : ℕ) (hi : i < n) (s : Fin (n + 3)) (hs : s ∈ P0 n) :
    wC n i s = if i % 2 = 1 then 1 else 0 := by
  have hs' := (mem_P0 n s).1 hs
  have hm : ¬ (3 ≤ s.val ∧ s.val < 3 + i) := by omega
  by_cases hp : i % 2 = 1 <;> simp [wC, hs, hm, hp]

/-- Consecutive labels differ on the end sites. -/
theorem wC_far_ne (i : ℕ) (hi : i + 1 < n) (s : Fin (n + 3)) (hs : s ∈ P0 n) :
    wC n (i + 1) s ≠ wC n i s := by
  rw [wC_far n (i + 1) hi s hs, wC_far n i (by omega) s hs]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have : (i + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : ¬ (i + 1) % 2 = 1 := by omega
    simp [h, this]

/-- Off the end sites and the marker sites the labels vanish. -/
theorem wC_low (i : ℕ) (s : Fin (n + 3)) (h0 : 0 < s.val) (h3 : s.val < 3)
    (hn : s.val < n + 2) : wC n i s = 0 := by
  have hs : s ∉ P0 n := by
    intro h
    have h' := (mem_P0 n s).1 h
    omega
  have hm : ¬ (3 ≤ s.val ∧ s.val < 3 + i) := by omega
  simp [wC, hs, hm]

theorem wC_ne (i j : ℕ) (hij : i < j) (hj : j < n) : wC n i ≠ wC n j := by
  intro h
  have h' := congrFun h (⟨3 + i, by omega⟩ : Fin (n + 3))
  have hs : (⟨3 + i, by omega⟩ : Fin (n + 3)) ∉ P0 n := by rw [mem_P0]; simp only; omega
  have e1 : wC n i ⟨3 + i, by omega⟩ = 0 := by simp [wC, hs]
  have e2 : wC n j ⟨3 + i, by omega⟩ = 1 := by
    have : 3 + i < 3 + j := by omega
    simp [wC, hs, this]
  rw [e1, e2] at h'
  exact absurd h' (by decide)

theorem wS_ne (i : ℕ) : wS n ≠ wC n i := by
  intro h
  have h' := congrFun h (s1 n)
  rw [wC_low n i (s1 n) (by simp [s1]) (by simp [s1]) (by simp [s1])] at h'
  simp [wS] at h'

theorem eC_ne_zero (x : Fin (n + 3)) : eC n x ≠ 0 := by
  intro h
  have := congrFun h x
  simp [eC] at this

end Cfg

/-! ## 3. The operators and the terms -/

section Fam
variable (n k : ℕ) (cL : Fin (n + 3)) (X : ℕ → Op (n + 3))

/-- The opaque leaf of every terminal shell: `E_{0, e_cL}`. -/
def leafO : Op (n + 3) := Matrix.single (0 : Config (n + 3)) (eC n cL) 1

/-- The opaque seed of the word: `E_{w_0, wS}`. -/
def seedO : Op (n + 3) := Matrix.single (wC n 0) (wS n) 1

/-- **The rotation of level `i`**: `E_{w_{i+1}, 0} + E_{w_i, e_cL}` plus the extra summand `X i`. -/
def Tm (i : ℕ) : Op (n + 3) :=
  Matrix.single (wC n (i + 1)) (0 : Config (n + 3)) 1 + Matrix.single (wC n i) (eC n cL) 1 + X i

/-- A tag with clock `t` and window `S`. -/
def sI (t : ℕ) (S : Finset (Fin (n + 3))) : SInfo (n + 3) := ⟨t, .base, 0, 1, S, [], ∅⟩

/-- The terminal shell (expression): window `{1}`, clock `0`, over the leaf. -/
def eT : CEx (n + 3) :=
  .shell (sI n 0 {s1 n}) 1 QPBXEncFChk.κ1 (.leaf .start (leafO n cL)) 0 (fun j => j.elim0)
    (fun j => j.elim0)

/-- The terminal shell (labelled): the pair `(y, y')` on `{1}`. -/
def tT (y' : Config (n + 3)) : CLEx (n + 3) :=
  .shell (sI n 0 {s1 n}) 1 QPBXEncFChk.κ1 {s1 n} 0 y' (.opq (.leaf .start (leafO n cL))) 0
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

/-- The level `i` (expression): a shell on all sites, clock `1`, over `conj (T_i) (terminal)`. -/
def eP (i : ℕ) : CEx (n + 3) :=
  .shell (sI n 1 Finset.univ) 1 QPBXEncFChk.κ1 (.conj (Tm n cL X i) (eT n cL)) 0 (fun j => j.elim0)
    (fun j => j.elim0)

/-- The level `i` (labelled): the pair `(w_{i+1}, w_i)` on all sites. -/
def tP (y' : Config (n + 3)) (i : ℕ) : CLEx (n + 3) :=
  .shell (sI n 1 Finset.univ) 1 QPBXEncFChk.κ1 Finset.univ (wC n (i + 1)) (wC n i)
    (.un (.conj (Tm n cL X i)) ∅ 0 0 (tT n cL y')) 0
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

/-- The word (expression): the opaque seed and the `k` levels. -/
def eW : CEx (n + 3) := .word 1 (.leaf .start (seedO n)) k (fun i => eP n cL X i.val)

/-- The word (labelled): no labelled slot. -/
def tW (y' : Config (n + 3)) : CLEx (n + 3) :=
  .word 1 ∅ 0 0 (.opq (.leaf .start (seedO n))) k (fun _ => ∅) (fun _ => 0) (fun _ => 0)
    (fun i => tP n cL X y' i.val)

/-- **The root (expression)**: a shell on all sites, clock `tR`, over the word. -/
def eR (cR : ℕ) : CEx (n + 3) :=
  .shell (sI n cR Finset.univ) 1 QPBXEncFChk.κ1 (eW n k cL X) 0 (fun j => j.elim0)
    (fun j => j.elim0)

/-- **The root (labelled)**: the pair `(w_k, wS)` on all sites. -/
def tR (cR : ℕ) (y' : Config (n + 3)) : CLEx (n + 3) :=
  .shell (sI n cR Finset.univ) 1 QPBXEncFChk.κ1 Finset.univ (wC n k) (wS n) (tW n k cL X y') 0
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)

/-! ## 4. The values -/

/-- The terminal shell: `½ (E_{0, e} − E_{e, 0})`, if `y'` is the label of `e_cL` on `{1}`. -/
theorem lEvalC_tT (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n)) :
    lEvalC (tT n cL y') =
      (1 / 2 : ℂ) • (Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) -
        Matrix.single (eC n cL) (0 : Config (n + 3)) 1) := by
  have ha : Agree ({s1 n} : Finset (Fin (n + 3))) 0 (0 : Config (n + 3)) := fun _ _ => rfl
  have hb : Agree ({s1 n} : Finset (Fin (n + 3))) y' (eC n cL) := by
    intro x hx
    rw [Finset.mem_singleton.1 hx, hy]
  rw [tT, shell0_eval, lEvalC_leaf, leafO, cmp_single _ _ _ _ _ ha hb,
    Matrix.conjTranspose_single]
  simp

/-- The conjugated terminal shell: `½ (E_{w_{i+1}, w_i} − E_{w_i, w_{i+1}})`, if the extra summand
has no entry in the columns `0` and `e_cL`. -/
theorem conj_tT (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n)) (i : ℕ)
    (hX0 : X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) = 0)
    (hX1 : X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) = 0) :
    lEvalC (.un (.conj (Tm n cL X i)) ∅ 0 0 (tT n cL y')) =
      (1 / 2 : ℂ) • (Matrix.single (wC n (i + 1)) (wC n i) (1 : ℂ) -
        Matrix.single (wC n i) (wC n (i + 1)) 1) := by
  have he : eC n cL ≠ (0 : Config (n + 3)) := eC_ne_zero n cL
  have h1 : Tm n cL X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) =
      Matrix.single (wC n (i + 1)) (eC n cL) 1 := by
    rw [Tm, Matrix.add_mul, Matrix.add_mul, hX0, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ he]
    simp
  have h2 : Tm n cL X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) =
      Matrix.single (wC n i) (0 : Config (n + 3)) 1 := by
    rw [Tm, Matrix.add_mul, Matrix.add_mul, hX1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ he.symm]
    simp
  have h3 : Matrix.single (wC n (i + 1)) (eC n cL) (1 : ℂ) *
      Matrix.conjTranspose (Tm n cL X i) = Matrix.single (wC n (i + 1)) (wC n i) 1 := by
    have := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one] at this
    calc Matrix.single (wC n (i + 1)) (eC n cL) (1 : ℂ) * Matrix.conjTranspose (Tm n cL X i)
        = Matrix.single (wC n (i + 1)) (0 : Config (n + 3)) (1 : ℂ) *
            (Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) *
              Matrix.conjTranspose (Tm n cL X i)) := by
          rw [← Matrix.mul_assoc, Matrix.single_mul_single_same, mul_one]
      _ = _ := by rw [this, Matrix.single_mul_single_same, mul_one]
  have h4 : Matrix.single (wC n i) (0 : Config (n + 3)) (1 : ℂ) *
      Matrix.conjTranspose (Tm n cL X i) = Matrix.single (wC n i) (wC n (i + 1)) 1 := by
    have := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
      star_one] at this
    calc Matrix.single (wC n i) (0 : Config (n + 3)) (1 : ℂ) * Matrix.conjTranspose (Tm n cL X i)
        = Matrix.single (wC n i) (eC n cL) (1 : ℂ) *
            (Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) *
              Matrix.conjTranspose (Tm n cL X i)) := by
          rw [← Matrix.mul_assoc, Matrix.single_mul_single_same, mul_one]
      _ = _ := by rw [this, Matrix.single_mul_single_same, mul_one]
  show Tm n cL X i * cmp ∅ 0 0 (lEvalC (tT n cL y')) * Matrix.conjTranspose (Tm n cL X i) = _
  rw [cmp_empty, lEvalC_tT n cL y' hy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, h1, h2, h3, h4]

/-- **The level `i`**: `¼ (E_{w_{i+1}, w_i} − E_{w_i, w_{i+1}})`. -/
theorem lEvalC_tP (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n)) (i : ℕ)
    (hi : i + 1 < n)
    (hX0 : X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) = 0)
    (hX1 : X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) = 0) :
    lEvalC (tP n cL X y' i) =
      (1 / 4 : ℂ) • (Matrix.single (wC n (i + 1)) (wC n i) (1 : ℂ) -
        Matrix.single (wC n i) (wC n (i + 1)) 1) := by
  have hne : wC n i ≠ wC n (i + 1) := wC_ne n i (i + 1) (by omega) hi
  have hent : ((1 / 2 : ℂ) • (Matrix.single (wC n (i + 1)) (wC n i) (1 : ℂ) -
      Matrix.single (wC n i) (wC n (i + 1)) 1) : Matrix (Config (n + 3)) (Config (n + 3)) ℂ)
        (wC n (i + 1)) (wC n i) = 1 / 2 := by
    simp [hne]
  rw [tP, shell0_eval, conj_tT n cL X y' hy i hX0 hX1, cmp_univ, hent, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_single]
  simp only [star_one]
  have : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [this, smul_sub, smul_sub]
  simp only [Matrix.smul_single, smul_eq_mul]
  norm_num

/-- **The word**: `4^{-k} E_{w_k, wS}`. -/
theorem lEvalC_tW (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n)) (hk : k + 1 ≤ n)
    (hX0 : ∀ i, X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) = 0)
    (hX1 : ∀ i, X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) = 0) :
    lEvalC (tW n k cL X y') = (1 / 4 : ℂ) ^ k • Matrix.single (wC n k) (wS n) (1 : ℂ) := by
  have h := G_chain (1 / 4 : ℂ) (wS n) k (wC n)
    (fun i j hij hj => wC_ne n i j hij (by omega)) (fun i _ => wS_ne n i)
  have hφ : (fun i : Fin k => cmp (∅ : Finset (Fin (n + 3))) 0 0 (lEvalC (tP n cL X y' i.val))) =
      fun i : Fin k => (1 / 4 : ℂ) • (Matrix.single (wC n (i.val + 1)) (wC n i.val) (1 : ℂ) -
        Matrix.single (wC n i.val) (wC n (i.val + 1)) 1) := by
    funext i
    rw [cmp_empty, lEvalC_tP n cL X y' hy i.val (by have := i.isLt; omega) (hX0 _) (hX1 _)]
  show (((1 : ℝ) : ℂ)) • QPBXMono.G (cmp ∅ 0 0 (lEvalC (.opq (.leaf .start (seedO n)))))
    (fun i : Fin k => cmp (∅ : Finset (Fin (n + 3))) 0 0 (lEvalC (tP n cL X y' i.val))) = _
  rw [hφ, cmp_empty, lEvalC_leaf, seedO, h]
  simp

/-- **The root entry** at `(w_k, wS)`: `½ · 4^{-k}`. -/
theorem lEvalC_tR_entry (cR : ℕ) (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n))
    (hk : k + 1 ≤ n)
    (hX0 : ∀ i, X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) = 0)
    (hX1 : ∀ i, X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) = 0) :
    lEvalC (tR n k cL X cR y') (wC n k) (wS n) = (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k := by
  rw [tR, shell0_eval, lEvalC_tW n k cL X y' hy hk hX0 hX1, cmp_univ]
  simp [wS_ne n k]

/-- **The family is nonvanishing.** -/
theorem lEvalC_tR_ne (cR : ℕ) (y' : Config (n + 3)) (hy : y' (s1 n) = eC n cL (s1 n))
    (hk : k + 1 ≤ n)
    (hX0 : ∀ i, X i * Matrix.single (0 : Config (n + 3)) (eC n cL) (1 : ℂ) = 0)
    (hX1 : ∀ i, X i * Matrix.single (eC n cL) (0 : Config (n + 3)) (1 : ℂ) = 0) :
    lEvalC (tR n k cL X cR y') ≠ 0 := by
  intro h
  have := lEvalC_tR_entry n k cL X cR y' hy hk hX0 hX1
  rw [h] at this
  have h4 : (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  exact h4 this.symm

end Fam

end QPEncL1
