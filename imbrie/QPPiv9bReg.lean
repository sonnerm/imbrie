import imbrie.QPBXTCCls
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QXFinal3
import imbrie.PPDefs

/-! # QPPiv9bReg · live cores of the local history and the absorption lemma (M8a, task 2)

Round-2 follow-up of M8a (2026-12-08). Log: `QP_PIV9B_log.md`. New file; no existing file edited.

**Live.** `LiveAt H t b`: `b ∈ H`, `b.k < t`, and no birth `b'` of `H` with `b.k < b'.k < t` has `b.B ⊆ b'.B`
("not absorbed before `t`"). A record-level notion; nothing about the run.

**§1 Pure register facts** (any history):
* `core_mem_applyRecs`, `core_mem_fReg`: a live birth's core `⟨B, a k, S⟩` is a core of the formal register at
  clock `t` (needs the clock order and same-clock separation (A4) of the history).
* `exists_live`: every birth before `t` has its quantum interval inside the quantum interval of a LIVE birth of
  no smaller clock (follow the absorbers upwards).

**§2 From local admissibility** (`PX.FH.LAdm`, Definition 7.2):
* `ladm_sub_of_meets` (**the run lemma, task 2**): a later birth `b'` whose quantum interval meets the
  quantum interval of a birth `b` that is live at `b'.k` contains it (`b.B ⊆ b'.B`). This is the closure
  clause `far` of `LAdm` read at the live core.
* `ladm_live_disjoint`: a birth live at `t` is met by no later birth before `t` (clause (i) of `safeK`).
* `ladm_live_sep`: two distinct live births at `t` are at `gap > ⌊A a^p⌋` for the tag `a` of the older one
  ((K1) between live cores, through `far` and (A4)).

**§3 On the run** (`histF`, the actual local history, on the unit box): `ladm_histF` (the local history is
`LAdm`), and `histF_sub_of_meets`, `histF_live_disjoint`, `histF_live_sep` at `F3`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPT2Code QXFinal3

namespace QPPiv9b

open PP PX.FH

/-! ## 0. Interval helpers -/

theorem gap_eq_zero_of_meets {I J : Iv} (h : I.Meets J) : I.gap J = 0 := by
  obtain ⟨h1, h2⟩ := h
  have hI := I.le
  have hJ := J.le
  unfold Iv.gap
  have : max I.lo J.lo - min I.hi J.hi - 1 ≤ 0 := by omega
  rw [max_eq_left this]
  rfl

theorem meets_of_sub {I J : Iv} (h : I.Sub J) : I.Meets J := by
  have := I.le
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem not_sub_of_gap_pos {I J : Iv} (h : 0 < I.gap J) : ¬ I.Sub J := fun hs => by
  rw [gap_eq_zero_of_meets (meets_of_sub hs)] at h
  exact lt_irrefl _ h

theorem not_meets_of_gap_pos {I J : Iv} (h : 0 < I.gap J) : ¬ I.Meets J := fun hm => by
  rw [gap_eq_zero_of_meets hm] at h
  exact lt_irrefl _ h

/-! ## 1. Live births and the register -/

/-- **`b` is live at clock `t`** in the history `H`: recorded before `t` and not absorbed (no birth of `H`
strictly between `b.k` and `t` has a quantum interval containing `b`'s). -/
def LiveAt (H : Hist) (t : ℕ) (b : BirthRec) : Prop :=
  b ∈ H ∧ b.k < t ∧ ∀ b' ∈ H, b.k < b'.k → b'.k < t → ¬ b.B.Sub b'.B

/-- The core a birth commits (`commitCC`). -/
def coreOf (a : ℕ → ℕ) (b : BirthRec) : Core := ⟨b.B, a b.k, b.S⟩

theorem LiveAt.mono {H : Hist} {t t' : ℕ} {b : BirthRec} (h : LiveAt H t b) (h1 : b.k < t') (h2 : t' ≤ t) :
    LiveAt H t' b :=
  ⟨h.1, h1, fun b' hb' k1 k2 => h.2.2 b' hb' k1 (lt_of_lt_of_le k2 h2)⟩

/-- **A birth that no later record of the list absorbs keeps its core.** -/
theorem core_mem_applyRecs (a : ℕ → ℕ) (x : CC) (b : BirthRec) (M : Hist)
    (hM : M.Pairwise fun r r' => r.k ≤ r'.k) (hb : b ∈ M)
    (hno : ∀ r ∈ M, r ≠ b → b.k ≤ r.k → ¬ b.B.Sub r.B) :
    coreOf a b ∈ (applyRecs a x M).cores := by
  induction M using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton M r ih =>
    rw [applyRecs_snoc, mem_commit_cores]
    rw [List.pairwise_append] at hM
    by_cases hr : r = b
    · subst hr
      right
      rfl
    · left
      have hbM : b ∈ M := by
        rcases List.mem_append.mp hb with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h).symm hr
      refine ⟨ih hM.1 hbM fun r' hr' => hno r' (List.mem_append_left _ hr'), ?_⟩
      exact hno r (List.mem_append_right _ (List.mem_singleton_self _)) hr
        (hM.2.2 b hbM r (List.mem_singleton_self _))

theorem ordered_le {H : Hist} (h : H.Ordered) : H.Pairwise fun r r' => r.k ≤ r'.k :=
  h.imp fun hr => by rcases hr with hr | hr <;> omega

/-- Two distinct members of a pairwise list are related one way or the other. -/
theorem pw_or {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (h.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (h.1 x hx')
      · exact ih h.2 hx' hy'

/-- (A4) read on two distinct records of one clock. -/
theorem sameClock_lt {Fp : FPar} {H : Hist} (hS : SameClockSep Fp H) {r r' : BirthRec} (hr : r ∈ H)
    (hr' : r' ∈ H) (hne : r ≠ r') (hk : r.k = r'.k) : Fp.sep (Fp.a r.k) < r.B.gap r'.B := by
  rcases pw_or hS hr hr' hne with h | h
  · exact h hk
  · have := h hk.symm
    rw [← hk, gap_comm'] at this
    exact this

/-- **A live birth's core is a core of the formal register at `t`.** -/
theorem core_mem_fReg {Fp : FPar} {H : Hist} (hO : H.Ordered) (hS : SameClockSep Fp H) {t : ℕ}
    {b : BirthRec} (hb : LiveAt H t b) : coreOf Fp.a b ∈ (fReg Fp.a H t).cores := by
  unfold fReg fRegFrom
  refine core_mem_applyRecs Fp.a CC.empty b (H.before t) ((ordered_le hO).filter _) ?_ ?_
  · exact List.mem_filter.mpr ⟨hb.1, decide_eq_true hb.2.1⟩
  · intro r hr hne hle
    obtain ⟨hrH, hrt⟩ := List.mem_filter.mp hr
    have hrt' : r.k < t := of_decide_eq_true hrt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hb.2.2 r hrH hlt hrt'
    · have := sameClock_lt hS hb.1 hrH (Ne.symm hne) heq
      exact not_sub_of_gap_pos (lt_of_le_of_lt (Nat.zero_le _) this)

/-- **Every birth before `t` lies in a live birth** (of no smaller clock). -/
theorem exists_live (H : Hist) (t : ℕ) : ∀ Q ∈ H, Q.k < t →
    ∃ P, LiveAt H t P ∧ Q.k ≤ P.k ∧ Q.B.Sub P.B := by
  intro Q
  induction' hn : t - Q.k using Nat.strong_induction_on with n ih generalizing Q
  intro hQ hQt
  by_cases hl : ∀ b' ∈ H, Q.k < b'.k → b'.k < t → ¬ Q.B.Sub b'.B
  · exact ⟨Q, ⟨hQ, hQt, hl⟩, le_rfl, ⟨le_rfl, le_rfl⟩⟩
  · push Not at hl
    obtain ⟨b', hb', h1, h2, hs⟩ := hl
    obtain ⟨P, hP, hk, hsub⟩ := ih (t - b'.k) (by omega) b' rfl hb' h2
    exact ⟨P, hP, by omega, subT hs hsub⟩

/-! ## 2. From local admissibility -/

section LAdm
variable {Fp : FPar} {hard : ℕ → Iv → Bool} {Q : Iv} {H : Hist}

/-- **The run lemma (task 2), local-admissibility form**: a later birth whose quantum interval meets the
quantum interval of a birth live at its clock contains it. -/
theorem ladm_sub_of_meets (hL : LAdm Fp hard Q H) {b b' : BirthRec} (hb : LiveAt H b'.k b)
    (hb' : b' ∈ H) (hm : b'.B.Meets b.B) : b.B.Sub b'.B := by
  have hc := core_mem_fReg hL.ordered hL.sep hb
  rcases hL.far b' hb' (coreOf Fp.a b) hc with h | h
  · exact h
  · exact absurd hm (not_meets_of_gap_pos (lt_of_le_of_lt (Nat.zero_le _) h))

/-- **A live birth at `t` is met by no later birth before `t`** (clause (i) of `safeK`). -/
theorem ladm_live_disjoint (hL : LAdm Fp hard Q H) {t : ℕ} {b b' : BirthRec} (hb : LiveAt H t b)
    (hb' : b' ∈ H) (h1 : b.k < b'.k) (h2 : b'.k < t) : ¬ b'.B.Meets b.B := fun hm =>
  hb.2.2 b' hb' h1 h2 (ladm_sub_of_meets hL (hb.mono h1 h2.le) hb' hm)

/-- **Two distinct live births are separated** by more than `⌊A a^p⌋` at the tag `a` of the older one. -/
theorem ladm_live_sep (hL : LAdm Fp hard Q H) {t : ℕ} {P P' : BirthRec} (hP : LiveAt H t P)
    (hP' : LiveAt H t P') (hne : P ≠ P') (hk : P.k ≤ P'.k) : Fp.sep (Fp.a P.k) < P.B.gap P'.B := by
  rcases lt_or_eq_of_le hk with hlt | heq
  · have hc := core_mem_fReg hL.ordered hL.sep (hP.mono hlt hP'.2.1.le)
    rcases hL.far P' hP'.1 (coreOf Fp.a P) hc with h | h
    · exact absurd h (hP.2.2 P' hP'.1 hlt hP'.2.1)
    · rw [gap_comm']
      exact h
  · exact sameClock_lt hL.sep hP.1 hP'.1 hne heq

end LAdm

/-! ## 3. On the run -/

section Run
variable {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **The actual local history is locally admissible** (on the unit box; upstream's T1-6 applied to the
admissible actual history `QPBX.adm_rHY`). -/
theorem ladm_histF (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (e : CD.Key) :
    LAdm (FPar.ofReg F.par) (fun _ _ => true) (QIv e) (locHist F γ L ω j e) := by
  obtain ⟨g, hA⟩ := QPBX.adm_rHY h hω L j
  exact restrict_mem_LAdm _ g _ _ hA (I1HistAdm.ofReg_mono F.par) (I1HistAdm.ofReg_sep F.par) (QIv e)

variable {P : DisorderLaw} {q : Par}

/-- **The run lemma (task 2) on the run at `F3`**: in the actual local history of a shell, on the unit box,
a later birth whose quantum interval meets the quantum interval of a birth live at its clock contains it. -/
theorem histF_sub_of_meets (hγ : (F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3 P q) γ ω L j).ord.idx) {b b' : BirthRec}
    (hb : LiveAt (QPBXTCCls.histF (F3 P q) γ L ω j i) b'.k b)
    (hb' : b' ∈ QPBXTCCls.histF (F3 P q) γ L ω j i) (hm : b'.B.Meets b.B) : b.B.Sub b'.B :=
  ladm_sub_of_meets (ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j _) hb hb' hm

/-- **Live births of the actual local history are met by no later birth** before `t`. -/
theorem histF_live_disjoint (hγ : (F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3 P q) γ ω L j).ord.idx) {t : ℕ} {b b' : BirthRec}
    (hb : LiveAt (QPBXTCCls.histF (F3 P q) γ L ω j i) t b)
    (hb' : b' ∈ QPBXTCCls.histF (F3 P q) γ L ω j i) (h1 : b.k < b'.k) (h2 : b'.k < t) :
    ¬ b'.B.Meets b.B :=
  ladm_live_disjoint (ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j _) hb hb' h1 h2

/-- **Distinct live births of the actual local history are `⌊A a^p⌋`-separated.** -/
theorem histF_live_sep (hγ : (F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3 P q) γ ω L j).ord.idx) {t : ℕ} {b b' : BirthRec}
    (hb : LiveAt (QPBXTCCls.histF (F3 P q) γ L ω j i) t b)
    (hb' : LiveAt (QPBXTCCls.histF (F3 P q) γ L ω j i) t b') (hne : b ≠ b') (hk : b.k ≤ b'.k) :
    (FPar.ofReg (F3 P q).par).sep ((FPar.ofReg (F3 P q).par).a b.k) < b.B.gap b'.B :=
  ladm_live_sep (ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j _) hb hb' hne hk

end Run

end QPPiv9b
