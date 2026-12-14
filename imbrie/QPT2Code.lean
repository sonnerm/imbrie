import imbrie.QPT2Cover
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPRun

/-! # QPT2Code · the canonical records of an actual capped shell, ShortCode (package T2C-SC)

Round QA (2026-12-07), package **T2C-SC**, a follow-up to T2C; log `QP_T2CSC_log.md` (the frozen
definition of `recs` is copied verbatim at its top).

**What is delivered.** The data `recs` and the fields `exec`, `short`, `mask_hard` of
`QPT2Cover.CoverHyp T F γ`, as theorems about the definition `QPT2Code.recs X` below.

**The record of a surviving term** (CP2-T §§1, 4, 8; CP2-B §10) is the label-flow program
`prog = push · histOps · pop · mask · compile flow` of T2A's machine, run from the anchor `lo e + 1`:

* `histOps`: the **actual local birth record** — the run's own history of its first `j` steps
  (`FC.rHY`, the history of `QPT2RL.fullRun`) restricted to the residual box `Q = [lo e + 1, hi e]`
  (`FH.Hist.restrict`, the restriction of LR's root locality), each birth with its pivot flag;
* `mask`: the **actual hard mask** on `Q` (`hardMask (F.n γ).τ0 ω`, the mask `SB.mask` of
  `QPT2RL.fullRun`), one bit per site;
* `compile flow`: the **exposed tree of the term** (CP2-T §1 table, §4.1 charge reconstruction):
  ports with their recorded charges, word/adjoint/diagonal/plus/shell nodes, the kept rows.

The first two parts are computed here from the actual run and sample. The third is the term's BX
record, which no Lean object constructs (there is no formal block expansion of the actual run):
it is supplied by the data structure `ActualBX F γ`, whose Prop fields are the part of the BX
identity that can be stated on the Lean side — the terms' operators sum to the actual shell
`Weak.A … i t` and each is nonzero (the *surviving* terms, CP2-T §4.2 and BX Theorem B). Hence
`recs` is nonempty at every actual capped shell (`recs_ne_nil`), and no term is dropped
(`recs_length`).

**Proved outright**: `exec` (every program runs: `run_compile`, `run_prog`), `mask_hard`, the
history and pivot parts of each record (`rec_hist`, `rec_piv`), the mask part (`rec_mask_sub`),
the code-length bound of the machine (`encOp_le`, `assemble_le`, `prog_length_le`).
**From the hypothesis structure `CountHyp`** (the counting step, CP2-T (6.2)–(6.3), (7.1)–(7.3);
CP2-P (3.3); the box bound): `short`, for `E_cat ≥ (K_bits + 1) log 2`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2Cover

namespace QPT2Code

open PX.FH (BirthRec)

/-! ## The exposed tree of a term and its label-flow program -/

/-- **Node kinds of the exposed tree** (CP2-T §1 table; §4.1: at unary and shell nodes the child
pair is an explicit function of the parent pair — equal, swapped, diagonal context, the fixed
plus pair; a shell has zero charge on its end cells). -/
inductive Kind where
  /-- a word vertex (or a split/cap: the pair is passed on; charges of the children add) -/
  | word
  /-- the adjoint branch: the two labels are exchanged -/
  | adj
  /-- the diagonal (forced) branch: right label := left label -/
  | diag
  /-- the fixed plus pair on `[cursor, cursor + len)` -/
  | plus (len : ℕ)
  /-- a shell: on leaving, the running label is restored on its end cells `(offset, length)` -/
  | shell (ends : List (ℤ × ℕ))

/-- **The exposed tree of a term** (CP2-T §§1, 4.1), positions relative to the parent's cursor:
a port (a terminal: opaque leaf, connector, stopped node) at offset `d` with its recorded charge on
the window at `d` (`[]`: charge zero, a nonpotential terminal), or a node at offset `d` of kind `k`
with its children and the kept rows `(clock, window offset, window length)` read on leaving. -/
inductive Flow where
  | port (d : ℤ) (q : List Bool)
  | node (d : ℤ) (k : Kind) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ))

/-- The operations on entering a node of kind `k` (after `push; move d; copyRL`). -/
def Kind.pre : Kind → List QPT2Cat.Op
  | .word => []
  | .adj => [.swap]
  | .diag => [.copyLR]
  | .plus len => [.clear len]
  | .shell _ => []

/-- The operations on leaving a node of kind `k` (before `ret`). -/
def Kind.post : Kind → List QPT2Cat.Op
  | .shell ends => ends.map fun e => .restR e.1 e.2
  | _ => []

/-- The kept rows of a node. -/
def rowOps (rows : List (ℕ × ℤ × ℕ)) : List QPT2Cat.Op := rows.map fun r => .row r.1 r.2.1 r.2.2

mutual
/-- **The label-flow program of an exposed tree** (T2A log, "The machine"): a port XORs its charge
into the running right label; a node descends (`push`), takes the running label as its left label
(`copyRL`), applies its kind, its children, emits its kept rows and returns keeping the running
label (`ret`). -/
def compile : Flow → List QPT2Cat.Op
  | .port d q => [.push, .move d, .flipR q, .ret]
  | .node d k kids rows =>
      [.push, .move d, .copyRL] ++ k.pre ++ compileL kids ++ rowOps rows ++ k.post ++ [.ret]
/-- The programs of a list of trees, concatenated. -/
def compileL : List Flow → List QPT2Cat.Op
  | [] => []
  | f :: fs => compile f ++ compileL fs
end

/-! ## Every compiled tree runs -/

/-- `s'` has the stack and the record parts (mask, history, pivots) of `s`. -/
def Keeps (s s' : MSt) : Prop :=
  s'.stack = s.stack ∧ s'.mask = s.mask ∧ s'.hist = s.hist ∧ s'.piv = s.piv

theorem Keeps.refl (s : MSt) : Keeps s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {s s' s'' : MSt} (h : Keeps s s') (h' : Keeps s' s'') : Keeps s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem run_rowOps (rows : List (ℕ × ℤ × ℕ)) :
    ∀ s : MSt, ∃ s', execOps (rowOps rows) s = some s' ∧ Keeps s s' := by
  induction rows with
  | nil => intro s; exact ⟨s, rfl, Keeps.refl s⟩
  | cons r rs ih =>
    intro s
    obtain ⟨s', h, hk⟩ := ih { s with rows := s.rows ++ [⟨r.1, mkIv s.cur (r.2.1, r.2.2),
      upIn s.zl (mkIv s.cur (r.2.1, r.2.2)), upIn s.zr (mkIv s.cur (r.2.1, r.2.2))⟩] }
    exact ⟨s', by simpa [rowOps, execOps, step] using h, hk⟩

theorem run_pre (k : Kind) (s : MSt) : ∃ s', execOps k.pre s = some s' ∧ Keeps s s' := by
  cases k <;> exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem run_restRs (ends : List (ℤ × ℕ)) :
    ∀ s : MSt, s.stack ≠ [] →
      ∃ s', execOps (ends.map fun e => QPT2Cat.Op.restR e.1 e.2) s = some s' ∧ Keeps s s' := by
  induction ends with
  | nil => intro s _; exact ⟨s, rfl, Keeps.refl s⟩
  | cons e es ih =>
    intro s hs
    obtain ⟨⟨c, l, r⟩, st, hst⟩ := List.exists_cons_of_ne_nil hs
    let s1 : MSt := { s with zr := fun x =>
        if s.cur + e.1 ≤ x ∧ x ≤ s.cur + e.1 + e.2 then r x else s.zr x }
    have h1 : step (.restR e.1 e.2) s = some s1 := by
      simp only [step, hst, s1]
    obtain ⟨s', h, hk⟩ := ih s1 (by simp [s1, hst])
    refine ⟨s', ?_, Keeps.trans ⟨rfl, rfl, rfl, rfl⟩ hk⟩
    simp only [List.map_cons, execOps, h1, Option.bind_some]
    exact h

theorem run_post (k : Kind) (s : MSt) (hs : s.stack ≠ []) :
    ∃ s', execOps k.post s = some s' ∧ Keeps s s' := by
  cases k with
  | shell ends => exact run_restRs ends s hs
  | _ => exact ⟨s, rfl, Keeps.refl s⟩

mutual
/-- **Every compiled tree runs**, from any state, and returns to its stack, mask, history and
pivots. -/
theorem run_compile : ∀ (f : Flow) (s : MSt), ∃ s', execOps (compile f) s = some s' ∧ Keeps s s'
  | .port d q, s => ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  | .node d k kids rows, s => by
    let s1 : MSt := { s with cur := s.cur + d, zl := s.zr, stack := (s.cur, s.zl, s.zr) :: s.stack }
    have e1 : execOps [.push, .move d, .copyRL] s = some s1 := rfl
    obtain ⟨s2, h2, k2⟩ := run_pre k s1
    obtain ⟨s3, h3, k3⟩ := run_compileL kids s2
    obtain ⟨s4, h4, k4⟩ := run_rowOps rows s3
    have k14 : Keeps s1 s4 := (k2.trans k3).trans k4
    obtain ⟨s5, h5, k5⟩ := run_post k s4 (by rw [k14.1]; simp [s1])
    have k15 : Keeps s1 s5 := k14.trans k5
    have hst : s5.stack = (s.cur, s.zl, s.zr) :: s.stack := k15.1
    refine ⟨{ s5 with cur := s.cur, zl := s.zl, stack := s.stack }, ?_, ?_⟩
    · simp only [compile, execOps_append, e1, Option.bind_some, h2, h3, h4, h5]
      simp [execOps, step, hst]
    · exact ⟨rfl, k15.2.1, k15.2.2.1, k15.2.2.2⟩
theorem run_compileL : ∀ (fs : List Flow) (s : MSt),
    ∃ s', execOps (compileL fs) s = some s' ∧ Keeps s s'
  | [], s => ⟨s, rfl, Keeps.refl s⟩
  | f :: fs, s => by
    obtain ⟨s1, h1, k1⟩ := run_compile f s
    obtain ⟨s2, h2, k2⟩ := run_compileL fs s1
    exact ⟨s2, by simp only [compileL, execOps_append, h1, Option.bind_some, h2], k1.trans k2⟩
end

/-! ## The actual local history and mask as programs -/

/-- An interval relative to the cursor `c`: `(lo − c, hi − lo)`. -/
def relIv (c : ℤ) (I : PP.Iv) : ℤ × ℕ := (I.lo - c, (I.hi - I.lo).toNat)

theorem mkIv_relIv (c : ℤ) (I : PP.Iv) : mkIv c (relIv c I) = I := by
  obtain ⟨lo, hi, hle⟩ := I
  simp only [mkIv, relIv, PP.Iv.mk.injEq]
  omega

/-- **The program of a local history**, from the cursor `c`: for each birth, move to the left end of
its waiting interval and record it (its intervals relative to that point), with its pivot flag. -/
def histOps (piv : BirthRec → Bool) : ℤ → List BirthRec → List QPT2Cat.Op
  | _, [] => []
  | c, r :: rs => .move (r.C.lo - c) ::
      .birth r.k (relIv r.C.lo r.C) (relIv r.C.lo r.B) (relIv r.C.lo r.S) (piv r) ::
        histOps piv r.C.lo rs

theorem run_histOps (piv : BirthRec → Bool) :
    ∀ (H : List BirthRec) (c : ℤ) (s : MSt), s.cur = c →
      ∃ s', execOps (histOps piv c H) s = some s' ∧ s'.stack = s.stack ∧ s'.mask = s.mask ∧
        s'.hist = s.hist ++ H ∧ s'.piv = s.piv ++ H.filter piv := by
  intro H
  induction H with
  | nil => intro c s _; exact ⟨s, rfl, rfl, rfl, by simp, by simp⟩
  | cons r rs ih =>
    intro c s hc
    have hβ : (⟨r.k, mkIv r.C.lo (relIv r.C.lo r.C), mkIv r.C.lo (relIv r.C.lo r.B),
        mkIv r.C.lo (relIv r.C.lo r.S)⟩ : BirthRec) = r := by
      rw [mkIv_relIv, mkIv_relIv, mkIv_relIv]
    let s1 : MSt := ⟨r.C.lo, s.zl, s.zr, s.stack, s.mask, s.hist ++ [r], s.rows,
      if piv r then s.piv ++ [r] else s.piv⟩
    have e1 : execOps [.move (r.C.lo - c),
        .birth r.k (relIv r.C.lo r.C) (relIv r.C.lo r.B) (relIv r.C.lo r.S) (piv r)] s =
        some s1 := by
      have hcur : s.cur + (r.C.lo - c) = r.C.lo := by omega
      simp only [execOps, step, Option.bind_some, hcur, hβ, s1]
    obtain ⟨s', h, hs1, hs2, hs3, hs4⟩ := ih r.C.lo s1 rfl
    refine ⟨s', ?_, hs1, hs2, ?_, ?_⟩
    · have : histOps piv c (r :: rs) = [QPT2Cat.Op.move (r.C.lo - c),
          QPT2Cat.Op.birth r.k (relIv r.C.lo r.C) (relIv r.C.lo r.B) (relIv r.C.lo r.S) (piv r)] ++
          histOps piv r.C.lo rs := rfl
      rw [this, execOps_append, e1, Option.bind_some]
      exact h
    · rw [hs3]; simp [s1]
    · rw [hs4]
      by_cases hp : piv r = true <;> simp [s1, hp]

/-- **The mask bits** of the `m` sites from `q`: the hard mask `|Γ_x| ≥ τ_0` at the sample. -/
def maskBits (τ0 : ℝ) (ω : Disorder) (q : ℤ) (m : ℕ) : List Bool :=
  (List.range m).map fun i : ℕ => Birth.Stage.hardMask τ0 ω (q + (i : ℤ))

theorem mem_sitesOf_maskBits {τ0 : ℝ} {ω : Disorder} {q : ℤ} {m : ℕ} {x : ℤ}
    (hx : x ∈ sitesOf q (maskBits τ0 ω q m)) :
    q ≤ x ∧ x < q + m ∧ τ0 ≤ |transverse ω x| := by
  have hlen : (maskBits τ0 ω q m).length = m := by
    unfold maskBits; rw [List.length_map, List.length_range]
  simp only [sitesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_range, hlen] at hx
  obtain ⟨i, ⟨hi, hb⟩, rfl⟩ := hx
  have hg : (maskBits τ0 ω q m).getD i false = Birth.Stage.hardMask τ0 ω (q + i) := by
    unfold maskBits
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hg] at hb
  refine ⟨by omega, by omega, ?_⟩
  simpa [Birth.Stage.hardMask] using hb

/-! ## The record of a term -/

/-- **A surviving term of the expansion** (CP2-T §§1, 4): its exposed tree (ports, nodes, kept
rows) and its pivot rule on the local births (CP2-T §4.1: "the pivot rule is deterministic from the
reconstructed changed labels, side and history"). -/
structure Term where
  flow : Flow
  piv : BirthRec → Bool

/-- The residual box `Q = [lo e + 1, hi e]` as an interval (`hi e` raised to `lo e + 1` if below). -/
def QIv (e : CD.Key) : PP.Iv := ⟨CD.lo e + 1, max (CD.lo e + 1) (CD.hi e), le_max_left _ _⟩

/-- **The actual local birth record**: the run's own history of its first `j` steps (`FC.rHY`, the
history of `QPT2RL.fullRun`) restricted to `Q` (LR's restriction, `FH.Hist.restrict`). -/
def locHist (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) : List BirthRec :=
  PX.FH.Hist.restrict (QIv e) (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j)

/-- The number of sites of `Q`. -/
def mQ (e : CD.Key) : ℕ := (CD.hi e - CD.lo e).toNat

/-- **The label-flow program of a term** at the key `e`, run from `lo e + 1`: the actual local history
(with the term's pivot flags), back to the anchor, the actual hard mask on `Q`, the term's tree. -/
def prog (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) (τ : Term) :
    List QPT2Cat.Op :=
  QPT2Cat.Op.push :: histOps τ.piv (CD.lo e + 1) (locHist F γ L ω j e) ++
    [QPT2Cat.Op.pop, QPT2Cat.Op.mask (maskBits (F.n γ).τ0 ω (CD.lo e + 1) (mQ e))] ++ compile τ.flow

/-- **Every program runs** from the anchor; its final state carries the actual local history, the
term's pivots among it, and the actual hard mask on `Q`. -/
theorem run_prog (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) (τ : Term) :
    ∃ s, execOps (prog F γ L ω j e τ) (init (CD.lo e + 1)) = some s ∧
      s.mask = sitesOf (CD.lo e + 1) (maskBits (F.n γ).τ0 ω (CD.lo e + 1) (mQ e)) ∧
      s.hist = locHist F γ L ω j e ∧ s.piv = (locHist F γ L ω j e).filter τ.piv := by
  set q := CD.lo e + 1
  set H := locHist F γ L ω j e
  set b := maskBits (F.n γ).τ0 ω q (mQ e)
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps τ.piv H q s0 rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [.pop, .mask b] s1 = some s2 := by
    simp [execOps, step, k1, s0, s2]
  obtain ⟨s3, h3, k3⟩ := run_compile τ.flow s2
  refine ⟨s3, ?_, ?_, ?_, ?_⟩
  · have : prog F γ L ω j e τ = [QPT2Cat.Op.push] ++ histOps τ.piv q H ++
        [QPT2Cat.Op.pop, QPT2Cat.Op.mask b] ++ compile τ.flow := rfl
    rw [this, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some, h3]
  · rw [k3.2.1]
    have hm : s1.mask = ∅ := km
    simp [s2, hm]
  · rw [k3.2.2.1]; simp [s2, kh, s0, QPT2Cat.init]
  · rw [k3.2.2.2]; simp [s2, kp, s0, QPT2Cat.init]

/-! ## The actual expansion (interface) and the records `recs` -/

/-- **The surviving terms of the actual block expansion** of every actual capped shell (CP2-T §§1,
4.2; BX Theorem B; CP2-B §10): for each shell, its terms (exposed tree and pivot rule) and their
operators. No Lean object constructs the formal block expansion of the actual run; these are the
data of that expansion, with the two properties of it that are statements about Lean objects:
the terms' operators **sum to the actual shell** `A_t` (the expansion is an operator identity at
the actual sample, CP2-T §4.2 "every nonzero actual term has exactly the reconstruction just
described"; the commutator cancellation of JEB §2.3 deletes paired terms without altering the sum),
and each listed term is **nonzero** (the surviving terms). -/
structure ActualBX (F : RuleFam) (γ : ℝ) where
  /-- the surviving terms of the shell `(i, t)` of the state after `j` steps (data) -/
  terms : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), List Term
  /-- the operator of a term (data) -/
  op : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Term → MBL.Op L
  /-- the expansion is an identity at the actual sample (CP2-T §4.2, BX Theorem B) -/
  expand : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      Weak.A (F.Pr γ ω) (St F γ ω L j) i t = ((terms L ω j i t).map (op L ω j i t)).sum
  /-- the listed terms survive (CP2-T §4.2, §8: "every nonzero actual expansion term") -/
  surv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ terms L ω j i t, op L ω j i t τ ≠ 0

/-- The one-node term: a word vertex with no child and no kept row. -/
def unitTerm : Term := ⟨.node 0 .word [] [], fun _ => false⟩

/-- **Witness: `ActualBX` is consistent** — the one-term expansion `A_t = A_t` (one term when
`A_t ≠ 0`). It also shows what `ActualBX` does *not* fix: this expansion carries no kept row, so
for it the budget field (CP2-B (10.2)) would be a denominator-free bound, false in general. The
expansion meant by `recs` is the BX one (CP2-T §1); `ActualBX` only records its identity. -/
def trivialBX (F : RuleFam) (γ : ℝ) : ActualBX F γ where
  terms := fun L ω j i t =>
    if Weak.A (F.Pr γ ω) (St F γ ω L j) i t = 0 then [] else [unitTerm]
  op := fun L ω j i t _ => Weak.A (F.Pr γ ω) (St F γ ω L j) i t
  expand := fun L ω j i t _ => by
    by_cases h : Weak.A (F.Pr γ ω) (St F γ ω L j) i t = 0
    · simp [h]
    · simp [h]
  surv := fun L ω j i t _ τ hτ => by
    by_cases h : Weak.A (F.Pr γ ω) (St F γ ω L j) i t = 0
    · simp [h] at hτ
    · exact h

variable {F : RuleFam} {γ : ℝ}

/-- **The canonical records of the surviving terms of an actual shell** (the data `recs` of
`QPT2Cover.CoverHyp`): for each term of the actual expansion, its label-flow program at the key
`e` of the record `i` (actual local history with the term's pivots, actual hard mask on `Q`, the
term's exposed tree) with the final state of its run from `lo e + 1`. Every program runs
(`run_prog`), so no term is dropped (`recs_length`). -/
def recs (X : ActualBX F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : List (List QPT2Cat.Op × MSt) :=
  (X.terms L ω j i t).filterMap fun τ =>
    (execOps (prog F γ L ω j (key F γ ω L j i) τ)
      (QPT2Cat.init (CD.lo (key F γ ω L j i) + 1))).map
        fun s => (prog F γ L ω j (key F γ ω L j i) τ, s)

theorem mem_recs {X : ActualBX F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {p : List QPT2Cat.Op × MSt} :
    p ∈ recs X L ω j i t ↔ ∃ τ ∈ X.terms L ω j i t, p.1 = prog F γ L ω j (key F γ ω L j i) τ ∧
      execOps (prog F γ L ω j (key F γ ω L j i) τ)
        (QPT2Cat.init (CD.lo (key F γ ω L j i) + 1)) = some p.2 := by
  unfold recs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨τ, hτ, hp⟩
    rw [Option.map_eq_some_iff] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact ⟨τ, hτ, rfl, hs⟩
  · rintro ⟨τ, hτ, h1, h2⟩
    refine ⟨τ, hτ, ?_⟩
    rw [h2, Option.map_some]
    obtain ⟨a, b⟩ := p
    simp only at h1
    rw [h1]

theorem length_filterMap_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap_of_isSome f l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **No term is dropped**: one record per surviving term. -/
theorem recs_length (X : ActualBX F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    (recs X L ω j i t).length = (X.terms L ω j i t).length := by
  unfold recs
  refine length_filterMap_of_isSome _ _ fun τ _ => ?_
  obtain ⟨s, hs, -⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  rw [hs]
  rfl

/-- **The records of an actual capped shell are not empty** (the shell's operator is nonzero there,
`QPT2Cover.tM_lt_of_cap_lt_one`, and it is the sum of the terms' operators). -/
theorem recs_ne_nil (X : ActualBX F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) : recs X L ω j i t ≠ [] := by
  intro h0
  have hl : (X.terms L ω j i t).length = 0 := by rw [← recs_length, h0]; rfl
  have hA := X.expand L ω j i t hf
  rw [List.length_eq_zero_iff.mp hl, List.map_nil, List.sum_nil] at hA
  have hpos := (tM_lt_of_cap_lt_one hf.2.2.2.1 hf.2.2.2.2.2).1
  rw [hA, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ## The fields `exec` and `mask_hard`, and the record parts -/

/-- **ShortCode (a), the field `exec`**: each record is the run of its program from `lo e + 1`. -/
theorem exec (X : ActualBX F γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        execOps p.1 (QPT2Cat.init (CD.lo (key F γ ω L j i) + 1)) = some p.2 := by
  intro L ω j i t _ p hp
  obtain ⟨τ, -, h1, h2⟩ := mem_recs.mp hp
  rw [h1]
  exact h2

/-- **The parts of a record read off the actual run**: its history is the actual local birth record,
its pivots are among them (the term's pivot rule), its mask is the actual hard mask on `Q`. -/
theorem rec_parts (X : ActualBX F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {p : List QPT2Cat.Op × MSt} (hp : p ∈ recs X L ω j i t) :
    ∃ τ ∈ X.terms L ω j i t, p.1 = prog F γ L ω j (key F γ ω L j i) τ ∧
      (toClass p.2).hist = locHist F γ L ω j (key F γ ω L j i) ∧
      (toClass p.2).piv = (locHist F γ L ω j (key F γ ω L j i)).filter τ.piv ∧
      (toClass p.2).mask = sitesOf (CD.lo (key F γ ω L j i) + 1)
        (maskBits (F.n γ).τ0 ω (CD.lo (key F γ ω L j i) + 1) (mQ (key F γ ω L j i))) := by
  obtain ⟨τ, hτ, h1, h2⟩ := mem_recs.mp hp
  obtain ⟨s, hs, hm, hh, hpv⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  rw [hs, Option.some.injEq] at h2
  subst h2
  exact ⟨τ, hτ, h1, hh, hpv, hm⟩

/-- **The mask of a record**: sites of `Q = [lo e + 1, hi e]`, each hard at the actual sample. -/
theorem rec_mask_sub (X : ActualBX F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {p : List QPT2Cat.Op × MSt} (hp : p ∈ recs X L ω j i t) {x : ℤ}
    (hx : x ∈ (toClass p.2).mask) :
    x ∈ Qu (key F γ ω L j i) ∧ (F.n γ).τ0 ≤ |transverse ω x| := by
  obtain ⟨-, -, -, -, -, hm⟩ := rec_parts X hp
  rw [hm] at hx
  obtain ⟨h1, h2, h3⟩ := mem_sitesOf_maskBits hx
  refine ⟨?_, h3⟩
  simp only [Qu, Finset.mem_Icc, mQ] at h2 ⊢
  omega

/-- **The field `mask_hard`**: the masked sites of a record in `Q` are hard at the actual sample. -/
theorem mask_hard (X : ActualBX F γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        ∀ x ∈ (toClass p.2).mask, x ∈ Qu (key F γ ω L j i) → (F.n γ).τ0 ≤ |transverse ω x| :=
  fun _ _ _ _ _ _ _ hp _ hx _ => (rec_mask_sub X hp hx).2

/-! ## The length of a code -/

/-- The binary digits of the numeric fields of an operation. -/
def fbits : QPT2Cat.Op → ℕ
  | .move d => nbits d.natAbs
  | .clear len => nbits len
  | .row t lo len => nbits t + nbits lo.natAbs + nbits len
  | .birth k C B S _ => nbits k + nbits C.1.natAbs + nbits C.2 + nbits B.1.natAbs + nbits B.2 +
      nbits S.1.natAbs + nbits S.2
  | .restR lo len => nbits lo.natAbs + nbits len
  | _ => 0

/-- The length of the bit window of an operation (`flipL`, `flipR`, `mask`). -/
def wlen : QPT2Cat.Op → ℕ
  | .flipL b => b.length
  | .flipR b => b.length
  | .mask b => b.length
  | _ => 0

theorem nbits_le_self (m : ℕ) : nbits m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [nbits]
    | succ m =>
      rw [nbits]
      have := ih ((m + 1) / 2) (by omega)
      omega

theorem nbits_small {c : ℕ} (h : c < 16) : nbits c ≤ 4 := nbits_le_of_lt_pow (by simpa using h)

/-- **The cost of one operation**: at most `20 + 2·(binary digits of its fields) + 3·(its window)`
bits (opcodes `≤ 13` cost `≤ 9` bits; an integer field `2 nbits + 2`, a natural `2 nbits + 1`, a
window `b` at most `3|b| + 1`). -/
theorem encOp_le (o : QPT2Cat.Op) : (encOp o).length ≤ 20 + 2 * fbits o + 3 * wlen o := by
  have h0 : nbits 0 ≤ 4 := nbits_small (by norm_num)
  have h1 : nbits 1 ≤ 4 := nbits_small (by norm_num)
  have h2 : nbits 2 ≤ 4 := nbits_small (by norm_num)
  have h3 : nbits 3 ≤ 4 := nbits_small (by norm_num)
  have h4 : nbits 4 ≤ 4 := nbits_small (by norm_num)
  have h5 : nbits 5 ≤ 4 := nbits_small (by norm_num)
  have h6 : nbits 6 ≤ 4 := nbits_small (by norm_num)
  have h7 : nbits 7 ≤ 4 := nbits_small (by norm_num)
  have h8 : nbits 8 ≤ 4 := nbits_small (by norm_num)
  have h9 : nbits 9 ≤ 4 := nbits_small (by norm_num)
  have h10 : nbits 10 ≤ 4 := nbits_small (by norm_num)
  have h11 : nbits 11 ≤ 4 := nbits_small (by norm_num)
  have h12 : nbits 12 ≤ 4 := nbits_small (by norm_num)
  have h13 : nbits 13 ≤ 4 := nbits_small (by norm_num)
  cases o with
  | flipL b =>
    have := nbits_le_self b.length
    simp only [encOp, fbits, wlen, List.length_append, natCode_length, bitsCode_length]
    omega
  | flipR b =>
    have := nbits_le_self b.length
    simp only [encOp, fbits, wlen, List.length_append, natCode_length, bitsCode_length]
    omega
  | mask b =>
    have := nbits_le_self b.length
    simp only [encOp, fbits, wlen, List.length_append, natCode_length, bitsCode_length]
    omega
  | birth k C B S pv =>
    simp only [encOp, fbits, wlen, ivCode, List.length_append, natCode_length, intCode_length,
      List.length_cons, List.length_nil]
    omega
  | _ =>
    simp only [encOp, fbits, wlen, List.length_append, natCode_length, intCode_length]
    omega

/-- **The length of a code**: `|assemble os| ≤ 20·#ops + 2·Σ fbits + 3·Σ wlen`. -/
theorem assemble_le (os : List QPT2Cat.Op) :
    (assemble os).length ≤
      20 * os.length + 2 * (os.map fbits).sum + 3 * (os.map wlen).sum := by
  induction os with
  | nil => simp [assemble]
  | cons o os ih =>
    rw [assemble_cons, List.length_append]
    have := encOp_le o
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    linarith

theorem histOps_length (piv : BirthRec → Bool) :
    ∀ (H : List BirthRec) (c : ℤ), (histOps piv c H).length = 2 * H.length
  | [], _ => rfl
  | r :: rs, _ => by
    simp only [histOps, List.length_cons, histOps_length piv rs]
    ring

theorem histOps_wlen (piv : BirthRec → Bool) :
    ∀ (H : List BirthRec) (c : ℤ), ((histOps piv c H).map wlen).sum = 0
  | [], _ => rfl
  | r :: rs, _ => by
    simp only [histOps, List.map_cons, List.sum_cons, histOps_wlen piv rs, wlen]

/-- The field digits of the history program do not read the pivot flags. -/
theorem histOps_fbits (piv piv' : BirthRec → Bool) :
    ∀ (H : List BirthRec) (c : ℤ),
      ((histOps piv c H).map fbits).sum = ((histOps piv' c H).map fbits).sum
  | [], _ => rfl
  | r :: rs, _ => by
    simp only [histOps, List.map_cons, List.sum_cons, histOps_fbits piv piv' rs, fbits]

theorem maskBits_length (τ0 : ℝ) (ω : Disorder) (q : ℤ) (m : ℕ) :
    (maskBits τ0 ω q m).length = m := by
  unfold maskBits; rw [List.length_map, List.length_range]

/-- The bits of the history part of a code (with no pivot flag; they are not read). -/
def histBits (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) : ℕ :=
  ((histOps (fun _ => false) (CD.lo e + 1) (locHist F γ L ω j e)).map fbits).sum

/-- **The length of the code of a record**, in terms of the size of the local history, the
binary digits of its fields, the number of sites of `Q` and the size of the term's tree program. -/
theorem prog_length_le (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key)
    (τ : Term) :
    (assemble (prog F γ L ω j e τ)).length ≤
      60 + 40 * (locHist F γ L ω j e).length + 2 * histBits F γ L ω j e + 3 * mQ e +
        20 * (compile τ.flow).length + 2 * ((compile τ.flow).map fbits).sum +
          3 * ((compile τ.flow).map wlen).sum := by
  refine (assemble_le _).trans (le_of_eq ?_)
  have hf := histOps_fbits τ.piv (fun _ => false) (locHist F γ L ω j e) (CD.lo e + 1)
  simp only [prog, histBits, List.cons_append, List.length_cons, List.length_append,
    List.map_cons, List.map_append, List.sum_cons, List.sum_append, histOps_length, histOps_wlen,
    hf, fbits, wlen, maskBits_length, List.length_nil, List.map_nil, List.sum_nil]
  ring

/-! ## ShortCode (b): the field `short` from the counting step -/

/-- **The counting step** (the part of CP2-T Theorem CP2-TypedCatalogue / CP2-P (3.3) that is about
the actual records, in the cost model of T2A's machine), with constants `c_Q, h_O, h_B, c_O, c_B,
c_W`, for each actual capped shell (principal grade `n`) and each of its terms:
* `box`: `|Q| ≤ c_Q n` — `QXFinal.box_len_of_ctx` (`|Q_g| ≤ 144978 a_{j+1}` from the context bound
  `CtxAll`) with `a_{j+1} ≤ n` (`QPT2Cover.scale_le_grade`);
* `hist_card`, `hist_bits`: the local history has `≤ h_O n` births and its program `≤ h_B n` field
  digits — CP2-P §3, (3.3) (births in clock order, endpoints relative to the previous birth; the
  forest-tag budget `Σ_k (|Q'|/a_k) log(G a_k) ≤ C n`);
* `flow_ops`: the term's tree program has `≤ c_O n` operations — CP2-T (6.3) (`≤ N` leaves, `≤ C_coll N`
  word-colleague packages of `≤ 32` nodes, §1.1), (0.1) `N < 3n`, and the kept rows `≤ V n`;
* `flow_bits`: its numeric fields have `≤ c_B n` binary digits — CP2-T §5 (every field of a package
  at scale `L` is `≤ K L` from one anchor), §5.1 (same-scale antichains: `≤ N/(β' L)` packages at
  scale `L`), (6.1) (`Σ_L log(e K L)/L ≤ S_all`), (6.2);
* `flow_win`: its port-charge windows have `≤ c_W n` bits — CP2-T (7.1)–(7.3)
  (`Σ_{P ∈ Pot(t)} M_P ≤ C_port m_t`, root and cut ports `≤ C_root^enc n`, `G` sites per unit tag). -/
structure CountHyp (X : ActualBX F γ) (cQ hO hB cO cB cW : ℝ) : Prop where
  box : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((Qu (key F γ ω L j i)).card : ℝ) ≤ cQ * grade F γ ω L j i
  hist_card : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((locHist F γ L ω j (key F γ ω L j i)).length : ℝ) ≤ hO * grade F γ ω L j i
  hist_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (histBits F γ L ω j (key F γ ω L j i) : ℝ) ≤ hB * grade F γ ω L j i
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ X.terms L ω j i t,
      ((compile τ.flow).length : ℝ) ≤ cO * grade F γ ω L j i
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ X.terms L ω j i t,
      (((compile τ.flow).map fbits).sum : ℝ) ≤ cB * grade F γ ω L j i
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ X.terms L ω j i t,
      (((compile τ.flow).map wlen).sum : ℝ) ≤ cW * grade F γ ω L j i

/-- The bits per unit grade of the code: `60 + 3c_Q + 40h_O + 2h_B + 20c_O + 2c_B + 3c_W`. -/
def Kbits (cQ hO hB cO cB cW : ℝ) : ℝ := 60 + 3 * cQ + 40 * hO + 2 * hB + 20 * cO + 2 * cB + 3 * cW

theorem card_Qu (e : CD.Key) : (Qu e).card = mQ e := by
  rw [Qu, Int.card_Icc, mQ]
  congr 1
  ring

variable {C θ0 β' : ℝ} {K : Count.Consts}

/-- The principal grade of an actual capped shell is at least `1` (`a_{j+1} ≥ a_0 ≥ 1`). -/
theorem one_le_grade (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) : 1 ≤ grade F γ ω L j i := by
  have hs := scale_le_grade h hf.1 hf.2.2.1
  have h0 : 1 ≤ (F.P γ).a 0 := h.valid.one_le_a0
  have hm : (F.P γ).a 0 ≤ (F.P γ).a (j + 1) := h.valid.a_mono.monotone (Nat.zero_le _)
  have he : CD.scale (key F γ ω L j i) = (F.P γ).a (j + 1) := rfl
  omega

/-- **ShortCode (b), the field `short`**, from the counting step: if
`E_cat ≥ (K_bits + 1) log 2`, every record of an actual capped shell has a code shorter than
`ℓ(n) = ⌊E_cat n / log 2⌋`. -/
theorem short (T : T2Par) (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (X : ActualBX F γ) {cQ hO hB cO cB cW : ℝ} (hC : CountHyp X cQ hO hB cO cB cW)
    (hE : (Kbits cQ hO hB cO cB cW + 1) * Real.log 2 ≤ Ecat T) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        (assemble p.1).length < budget T (grade F γ ω L j i) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, h1, -⟩ := mem_recs.mp hp
  set e := key F γ ω L j i
  set n := grade F γ ω L j i
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast one_le_grade h hf
  have hlen := prog_length_le F γ L ω j e τ
  rw [← h1] at hlen
  have hlenR : ((assemble p.1).length : ℝ) ≤
      60 + 40 * ((locHist F γ L ω j e).length : ℝ) + 2 * (histBits F γ L ω j e : ℝ) +
        3 * (mQ e : ℝ) + 20 * ((compile τ.flow).length : ℝ) +
        2 * (((compile τ.flow).map fbits).sum : ℝ) + 3 * (((compile τ.flow).map wlen).sum : ℝ) := by
    exact_mod_cast hlen
  have hQ := hC.box L ω j i t hf
  rw [card_Qu] at hQ
  have hK : ((assemble p.1).length : ℝ) + 1 ≤ (Kbits cQ hO hB cO cB cW + 1) * n := by
    have := hC.hist_card L ω j i t hf
    have := hC.hist_bits L ω j i t hf
    have := hC.flow_ops L ω j i t hf τ hτ
    have := hC.flow_bits L ω j i t hf τ hτ
    have := hC.flow_win L ω j i t hf τ hτ
    unfold Kbits
    linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEn : (Kbits cQ hO hB cO cB cW + 1) * n ≤ Ecat T * n / Real.log 2 := by
    rw [le_div_iff₀ hl]
    have hn0 : (0 : ℝ) ≤ n := by linarith
    calc (Kbits cQ hO hB cO cB cW + 1) * n * Real.log 2
        = (Kbits cQ hO hB cO cB cW + 1) * Real.log 2 * n := by ring
      _ ≤ Ecat T * n := mul_le_mul_of_nonneg_right hE hn0
  have hfl : (assemble p.1).length + 1 ≤ budget T n := by
    unfold budget
    apply Nat.le_floor
    push_cast
    linarith
  omega

/-! ## Assembly into `CoverHyp` -/

/-- **The remaining fields of `CoverHyp`, stated for `recs X`** (packages Cert, Lemma RL, budget):
copied from `QPT2Cover.CoverHyp` with its data `recs` replaced by `QPT2Code.recs X`. -/
structure RestHyp (T : T2Par) (X : ActualBX F γ) : Prop where
  cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)
  rl_gate : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ b ∈ (toClass p.2).piv,
        ((frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
          (ext (QuC (key F γ ω L j i)) ω) (b.k + 1)).gt b.B).1 = 1
  rl_row : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ r ∈ (toClass p.2).rows,
        rowVal T F γ L (Qu (key F γ ω L j i)) (toClass p.2) r (ext (QuC (key F γ ω L j i)) ω) =
          QPT2RL.actRow F γ L ω r
  budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
            Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
          ((recs X L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
            max 0

/-- **`CoverHyp` from this package**: data `recs X`, fields `exec`, `mask_hard` (proved), `short`
(from `CountHyp` and `E_cat ≥ (K_bits + 1) log 2`), the rest from `RestHyp`. -/
def toCoverHyp (T : T2Par) (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (X : ActualBX F γ) {cQ hO hB cO cB cW : ℝ} (hC : CountHyp X cQ hO hB cO cB cW)
    (hE : (Kbits cQ hO hB cO cB cW + 1) * Real.log 2 ≤ Ecat T) (R : RestHyp T X) :
    CoverHyp T F γ where
  recs := recs X
  exec := exec X
  short := short T h X hC hE
  cert := R.cert
  mask_hard := mask_hard X
  rl_gate := R.rl_gate
  rl_row := R.rl_row
  budget := R.budget

end QPT2Code
