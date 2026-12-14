import imbrie.QPBXEncF
import imbrie.QPBXTCSel
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm

/-! # QPBXEncFRun · ENC-CF: the expansion `toLExpF`, LAB-RUN-F and its split (statements, reduction)

Round of 2026-12-08, package **ENC-CF**; work order `BX_workorder11_enccf.md` §§4–5.
No existing file is edited.

* **§1** `toLExpF Y`: the labeled terms of `toLExpC Y`, coded by `QPBXEncF.toTermF`.
* **§2 guide-free functionals** of a labeled term: `portF U τ` (extra ports per pass against
  `toTermO`), `facF τ` (word colleagues), `bitsF U τ c` (the numeric bits of one pass, with
  local offsets for every port), `seedF U τ` (opaque leaf footprints on tracked sites).
  Proved: `facF_le_opsB` (`16 · facF ≤ opsB`).
* **§3 corrected Q-ROT functionals** (Dan's `QU_PLAN_NEST.md` §3.3, corrected):
  `newCells`, `born`, `BornMassU` (with `AJGood.UnitBox`); `termMassF`, `liveMassF` with a
  `fresh` flag: a shell pays its whole window once (`termMassF`) if it is terminal
  (`nSh cut prin = 0`) or fresh (the root, the first shells inside a connector or a word colleague
  below a connector: their labels are read from a reading point, not threaded), and otherwise pays
  only its window on the sites reborn in its life (`liveMassF`). No `C_rot` is hard-coded.
* **§4 frozen statements**: `LabRunStmtF` (LAB-RUN-F), the encoder inequality `EncMassStmt`
  (L1 of the split), `TermMassFStmt`, `LiveMassFStmt`, `SeedMassFStmt` (L2 of the split),
  `PortRunStmt`, `BitsRunFStmt` (the run halves of OPS-CF, BITS-CF).
* **§5 the reduction (proved)**: `labRunF_of_split`: L1 at `(Ce, Cb)`, L2 at `(Kt, Kl, Ks)` and
  OPS-RUN at `Ko` give LAB-RUN-F at `Kw = Ce (Kt + Kl + Ks) + Cb Ko` (explicit thresholds, in the
  style of `QPBXRunOps.opsRun_of_TL_K`); `labRunF_75000`: the numeric instance. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT

namespace QPBXEncF

open QPBXTC CLEx

/-! ## 1. The expansion coded by `toTermF` -/

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The connector-exposing expansion of a rule, coded by the charge-flow encoder.** -/
def toLExpF (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

/-- The surviving terms are those of `toLExpC` (definitional). -/
theorem ltsC_F (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpF Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

end Exp

/-! ## 2. Guide-free functionals of a labeled term -/

section Fun
variable {L : ℕ}

/-- The ports of a `conj` node, per pass, bounded guide-free: one per run of `ndS T` meeting `U`,
on each side. -/
def conjPorts (U : Finset ℤ) : UKind L → ℕ
  | .conj T => 2 * (grp (ndS T) (U ∩ ndS T)).card
  | _ => 0

/-- **Extra ports per pass of `toTermF` against `toTermO`**: one per opaque leaf, the `conj`
ports, and per word `3 m + 1` (header markers, two jumps per colleague, the seed's spine node). -/
def portF (U : Finset ℤ) : LEx L → ℕ
  | .opq _ => 1
  | .un k _ _ _ a => conjPorts U k + portF U a
  | .word _ _ _ _ a0 m _ _ _ as => 3 * m + 1 + portF U a0 + ∑ k : Fin m, portF U (as k)

/-- **The number of word colleagues** (contacts). -/
def facF : LEx L → ℕ
  | .opq _ => 0
  | .un _ _ _ _ a => facF a
  | .word _ _ _ _ a0 m _ _ _ as => m + facF a0 + ∑ k : Fin m, facF (as k)

/-- The bits of a port at cursor `c` whose charge lies in `A` (guide-free). -/
def lb (c : ℤ) (A : Finset ℤ) : ℕ :=
  if h : A.Nonempty then nbits ((A.min' h - c).natAbs + QPBXFlow.hullLen A) else 0

/-- The bits of the `conj` ports at cursor `c`: one port per run, both sides. -/
def conjBits (U : Finset ℤ) : UKind L → ℤ → ℕ
  | .conj T, c => 2 * ∑ R ∈ grp (ndS T) (U ∩ ndS T), lb c R
  | _, _ => 0

/-- **The numeric bits of one pass of `toTermF`, guide-free** (cursor semantics of `flF`): the
slots as in `QPBXFlow.bitsB` (`slotB`), plus the opaque leaf ports, the `conj` ports, per word two
bits per header marker, one spine displacement per factor (unsorted, so bounded by the hull of the
cursor and the anchors) and the two jumps of each colleague. -/
def bitsF (U : Finset ℤ) : LEx L → ℤ → ℕ
  | .opq e, c => lb c (U ∩ ndS (TEx.teval e))
  | .un k S _ _ a, c =>
      conjBits U k c +
        QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c') (fun c' => bitsF U a c') c
  | .word _ S0 _ _ a0 m S _ _ as, c =>
      2 * m +
        (m + 1) * nbits (QPBXFlow.hullLen (insert c (Finset.univ.image fun j : Fin (m + 1) =>
          Fin.cases (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
            (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
              else (QPBXW3.anch (as k)).getD c) j))) +
        QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bitsF U a0 c')
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c) +
        ∑ k : Fin m,
          (2 * lb (if h : (img (S k)).Nonempty then (img (S k)).min' h
              else (QPBXW3.anch (as k)).getD c) (img (S k) ∪ usubF (as k)) +
            QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsF U (as k) c')
              (if h : (img (S k)).Nonempty then (img (S k)).min' h
                else (QPBXW3.anch (as k)).getD c))

/-- **The opaque footprints on tracked sites** (the charges of opaque leaves are inside these). -/
def seedF (U : Finset ℤ) : LEx L → ℕ
  | .opq e => (U ∩ ndS (TEx.teval e)).card
  | .un _ _ _ _ a => seedF U a
  | .word _ _ _ _ a0 m _ _ _ as => seedF U a0 + ∑ k : Fin m, seedF U (as k)

/-- **Contacts are paid by OPS** (proved): `16 · facF τ ≤ opsB τ`. -/
theorem facF_le_opsB : ∀ τ : LEx L, 16 * facF τ ≤ QPBXFlow.opsB τ
  | .opq _ => by simp [facF, QPBXFlow.opsB]
  | .un k _ _ _ a => by
      have := facF_le_opsB a
      simp only [facF, QPBXFlow.opsB]
      omega
  | .word _ _ _ _ a0 m _ _ _ as => by
      have h0 := facF_le_opsB a0
      have hk : ∑ k : Fin m, 16 * facF (as k) ≤ ∑ k : Fin m, QPBXFlow.opsB (as k) :=
        Finset.sum_le_sum fun k _ => facF_le_opsB (as k)
      simp only [facF, QPBXFlow.opsB]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_add, Nat.mul_add, Finset.mul_sum]
      omega

end Fun

/-! ## 3. The corrected Q-ROT functionals -/

section Rot
variable {L : ℕ}

/-- **The cells of the tables born at step `t`** (a sound superset of the sites where `Tall_t` is
not label-transparent, `QPBXCarry.hCarry`; Dan's `newCells`). -/
def newCells (F : RuleFam) (γ : ℝ) (ω : Disorder) (L t : ℕ) : Finset (Fin L) :=
  Finset.univ.biUnion fun τ : TIdxG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L t).1 (F.runAt γ ω L t).2 =>
    (partG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2).cell (tCellG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
        (F.runAt γ ω L t).1 (F.runAt γ ω L t).2 τ)

/-- The sites reborn at a clock in `[lo, hi)`. -/
def born (F : RuleFam) (γ : ℝ) (ω : Disorder) (L lo hi : ℕ) : Finset (Fin L) :=
  (Finset.Ico lo hi).biUnion (newCells F γ ω L)

/-- **TERM-MASS-F**: the whole window of every exposed shell that is terminal (nothing exposed
below its principal) or **fresh** (`fr`: the root, and the first shells met inside a connector;
the flag is cleared under a principal and set under a connector). Each such shell is paid once,
by its mass. -/
def termMassF (cut : Note L → Bool) : Bool → CEx L → ℕ
  | _, .tex _ => 0
  | _, .leaf _ _ => 0
  | _, .res _ _ _ _ _ => 0
  | fr, .pinch e => termMassF cut fr e
  | fr, .offd e => termMassF cut fr e
  | fr, .conj _ e => termMassF cut fr e
  | fr, .note m e => if cut m then 0 else termMassF cut fr e
  | fr, .word _ s m sh => termMassF cut fr s + ∑ k : Fin m, termMassF cut fr (sh k)
  | fr, .shell σ _ _ p n _ cs =>
      (if fr || decide (QPBXTCSel.nSh cut p = 0) then σ.S.card else 0) +
        termMassF cut false p + ∑ k : Fin n, termMassF cut true (cs k)

/-- **LIVE-MASS-F**: every exposed shell that is neither terminal nor fresh pays its window on the
sites reborn in its life `[σ.clock, b)` (`b` the clock of the enclosing shell). Restarts at
connectors (fresh shells pay nothing here; their window is in `termMassF`). -/
def liveMassF (cut : Note L → Bool) (B : ℕ → ℕ → Finset (Fin L)) : Bool → ℕ → CEx L → ℕ
  | _, _, .tex _ => 0
  | _, _, .leaf _ _ => 0
  | _, _, .res _ _ _ _ _ => 0
  | fr, b, .pinch e => liveMassF cut B fr b e
  | fr, b, .offd e => liveMassF cut B fr b e
  | fr, b, .conj _ e => liveMassF cut B fr b e
  | fr, b, .note m e => if cut m then 0 else liveMassF cut B fr b e
  | fr, b, .word _ s m sh => liveMassF cut B fr b s + ∑ k : Fin m, liveMassF cut B fr b (sh k)
  | fr, b, .shell σ _ _ p n _ cs =>
      (if fr || decide (QPBXTCSel.nSh cut p = 0) then 0 else (σ.S ∩ B σ.clock b).card) +
        liveMassF cut B false σ.clock p + ∑ k : Fin n, liveMassF cut B true σ.clock (cs k)

/-- Sanity: with nothing reborn, the live mass is `0`. -/
theorem liveMassF_empty (cut : Note L → Bool) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), liveMassF cut (fun _ _ => ∅) fr b e = 0
  | _, _, .tex _ => rfl
  | _, _, .leaf _ _ => rfl
  | _, _, .res _ _ _ _ _ => rfl
  | fr, b, .pinch e => by simp [liveMassF, liveMassF_empty cut fr b e]
  | fr, b, .offd e => by simp [liveMassF, liveMassF_empty cut fr b e]
  | fr, b, .conj _ e => by simp [liveMassF, liveMassF_empty cut fr b e]
  | fr, b, .note m e => by simp [liveMassF, liveMassF_empty cut fr b e]
  | fr, b, .word _ s m sh => by
      simp [liveMassF, liveMassF_empty cut fr b s, fun k => liveMassF_empty cut fr b (sh k)]
  | fr, b, .shell σ _ _ p n _ cs => by
      simp [liveMassF, liveMassF_empty cut false σ.clock p,
        fun k => liveMassF_empty cut true σ.clock (cs k)]

/-- **BORN-MASS with the unit box** (corrects `QPBXLabRot.BornMassStmt`, which lacked it). -/
def BornMassU (F : RuleFam) (γ Cg Ci : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ (j : ℕ) (I : PP.Iv),
    ((∑ t ∈ Finset.range j, (newCells F γ ω L t ∩ clip L I).card : ℕ) : ℝ) ≤
      Cg * (F.Pr γ ω).a j + Ci * I.len

end Rot

/-! ## 4. Frozen statements -/

section Frozen
variable {F : RuleFam} {γ : ℝ}

/-- **LAB-RUN-F**: at every capped shell every surviving term has `labF (toL τ) ≤ K_w n`. -/
def LabRunStmtF (Y : YRuleC F γ) (Kw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (labF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤ Kw * grade F γ ω L j i

/-- **L1, the encoder inequality** (term side; open, the heart of ENC-CF): the least window of
pass 1 is at most `Ce` times the paid masses (the root and the terminal/fresh windows, the live
windows on reborn sites, the opaque footprints) plus `Cb` per contact. Route (work order §3): the
guide of a nonvanishing product path (the path lemma, §2 of the work order) with the far-cell
charges of each `conj` dropped has window at most this; `labF ≤ costF g` (`labF_le_costF`). -/
def EncMassStmt (Y : YRuleC F γ) (Ce Cb : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (labF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤
          Ce * ((termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
            (liveMassF (Y.cut L ω j i t) (born F γ ω L) true (j + 1)
              (texShellAtC F γ ω L j i t) : ℝ) +
            (seedF (usubF (toL τ)) (toL τ) : ℝ)) +
          Cb * ((facF (toL τ) : ℝ) + 1)

/-- **L2, TERM-MASS-F** (run side; the root, terminal and fresh windows, each once). -/
def TermMassFStmt (Y : YRuleC F γ) (Kt : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) ≤ Kt * grade F γ ω L j i

/-- **L2, LIVE-MASS-F** (run side; from `BornMassU`, chronology and the ply-2 overlap). -/
def LiveMassFStmt (Y : YRuleC F γ) (Kl : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (liveMassF (Y.cut L ω j i t) (born F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) ≤
        Kl * grade F γ ω L j i

/-- **L2, SEED-MASS-F** (term side, labeling-free: `usubF` and the leaves do not see labels). -/
def SeedMassFStmt (Y : YRuleC F γ) (Ks : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (seedF (usubF (toL τ)) (toL τ) : ℝ) ≤ Ks * grade F γ ω L j i

/-- **PORT-RUN** (the run half of OPS-CF): the extra ports per pass are `≤ K_p n`. -/
def PortRunStmt (Y : YRuleC F γ) (Kp : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (portF (usubF (toL τ)) (toL τ) : ℝ) ≤ Kp * grade F γ ω L j i

/-- **BITS-RUN-F** (the run half of BITS-CF; replaces `BitsRunStmtC` for this code): the
guide-free bits of one pass are `≤ K_f n`. Route: `bitsF ≤ bitsB + (port terms)` up to the
cursor shift of the seed, then the BITS-RUN geometry (`QPBXBitsGeo`) for `bitsB` and a local
offset bound for the ports (open). -/
def BitsRunFStmt (Y : YRuleC F γ) (Kf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (bitsF (usubF (toL τ)) (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) ≤ Kf * grade F γ ω L j i

end Frozen

/-! ## 5. The reduction -/

section Red
variable {F : RuleFam} {γ : ℝ}

/-- **LAB-RUN-F from its split** (explicit thresholds): L1 at `(Ce, Cb)`, TERM-MASS-F at `Kt`,
LIVE-MASS-F at `Kl`, SEED-MASS-F at `Ks`, OPS-RUN at `Ko` (contacts are paid by OPS:
`facF_le_opsB`) give LAB-RUN-F at every `Kw ≥ Ce (Kt + Kl + Ks) + Cb Ko`. -/
theorem labRunF_of_split {Y : YRuleC F γ} {Ce Cb Kt Kl Ks Ko Kw : ℝ} (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb)
    (hE : EncMassStmt Y Ce Cb) (hT : TermMassFStmt Y Kt) (hL : LiveMassFStmt Y Kl)
    (hS : SeedMassFStmt Y Ks) (hO : OpsRunStmtC Y Ko) (hKw : Ce * (Kt + Kl + Ks) + Cb * Ko ≤ Kw) :
    LabRunStmtF Y Kw := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := hE L ω j i t hf τ hτ
  have h2 := hT L ω j i t hf
  have h3 := hL L ω j i t hf
  have h4 := hS L ω j i t hf τ hτ
  have h5 := hO L ω j i t hf τ hτ
  have hfo := facF_le_opsB (toL τ)
  have hfo' : (facF (toL τ) : ℝ) + 1 ≤ ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) := by
    push_cast
    have : (16 * facF (toL τ) : ℝ) ≤ QPBXFlow.opsB (toL τ) := by exact_mod_cast hfo
    have : (0 : ℝ) ≤ facF (toL τ) := Nat.cast_nonneg _
    linarith
  have hm : (termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
      (liveMassF (Y.cut L ω j i t) (born F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) +
      (seedF (usubF (toL τ)) (toL τ) : ℝ) ≤ (Kt + Kl + Ks) * grade F γ ω L j i := by
    linarith
  have hc : (facF (toL τ) : ℝ) + 1 ≤ Ko * grade F γ ω L j i := le_trans hfo' h5
  calc _ ≤ _ := h1
    _ ≤ Ce * ((Kt + Kl + Ks) * grade F γ ω L j i) + Cb * (Ko * grade F γ ω L j i) := by
        gcongr
    _ = (Ce * (Kt + Kl + Ks) + Cb * Ko) * grade F γ ω L j i := by ring
    _ ≤ Kw * grade F γ ω L j i := mul_le_mul_of_nonneg_right hKw hn

/-- **The numeric instance**: at `Ce = 2` (two labels per paid site), Dan's `Kt = 570`,
`Kl = 1051`, OPS-RUN at `Ko = 151`, LAB-RUN-F holds at `75000` whenever `2 Ks + 151 Cb ≤ 71758`
(e.g. `Cb = 0`, `Ks ≤ 35879`). -/
theorem labRunF_75000 {Y : YRuleC F γ} {Cb Ks : ℝ} (hCb : 0 ≤ Cb)
    (hE : EncMassStmt Y 2 Cb) (hT : TermMassFStmt Y 570) (hL : LiveMassFStmt Y 1051)
    (hS : SeedMassFStmt Y Ks) (hO : OpsRunStmtC Y 151) (hK : 2 * Ks + 151 * Cb ≤ 71758) :
    LabRunStmtF Y 75000 :=
  labRunF_of_split (by norm_num) hCb hE hT hL hS hO (by linarith)

end Red

end QPBXEncF
