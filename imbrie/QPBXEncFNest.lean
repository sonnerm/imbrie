import imbrie.QPBXEncFChkFix
import imbrie.QPBXBitsGeo
import imbrie.QPBXCarry
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsCAsm

/-! # QPBXEncFNest · truth check: do the exposed windows of the run nest? (N1–N5)

Round of 2026-12-08; log `QP_ENCFNEST_log.md`. New file; no existing file is edited.

**N1 (nesting), proved in the run.** `NestW W e`: every exposed shell of `e` that is not inside
another shell of `e` has its window inside `W`, and recursively every shell's principal has the
same property with `W = σ.S`; connectors restart (`W = univ`: their top shells are fresh).
`NInv`: along the run, the expression of every record (pending record, atom) satisfies `NestW`
against the record's booking sites (pending: its base). It holds at the start, is carried by the
weak pass (`ninv_pass`; the one geometric input is `QPBXTCRows.winIn_tBook`: the largest window of
an admissible shell lies in `Σ_t`, which lies in the word's booking) and by the gated step
(`ninv_step`: rebooking only enlarges the sites, `phys_subset_rebook`). At the root,
`phys Σ_g ⊆ winS Σ_g (dl t) (dr t)` (`nestW_root`).

**N2 (escape mass), proved.** `escMassF_eq_zero_of_nestW` (term side) and
`escMass_zero_of_legal` / `escMass_F3` (in the run): `EscMassFStmt Y 0` for every rule `Y` of a
family with `FC.LegalRunHyp`, in particular for every rule at `F3` (so `YRuleF3CO γ`).
`labRunF_of_splitR0`: the repaired split without the escape term.

**N3 support, proved.** `ndS_Tall_sub`: the sites a step's unitary can change lie in the cells
with `T c' ≠ 1`; `ndS_Tall_run`: in the run, `ndS Tall_t ⊆ newCells t` (risk R6). `DInv`: every
exposed shell at ANY depth of a record's expression (connectors included) has its window inside
the record's booking sites (`dinv_texCAt`), so the tracked sites under a `conj Tall_t` node of the
chain of a record lie in that record's booking at clock `t` (an interval of sites, `Book`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP QPRun QPBXM QPBXW QPT2Cover QPBXT

namespace QPBXEncFNest

open QPBXEncF QPBXEncFChk QPBXTC

variable {L : ℕ}

/-! ## 1. The nesting property (term side) -/

/-- **`NestW W e`** (N1, precise form): every shell of `e` met before any other shell (through
`pinch`, `offd`, `conj`, `note`, word seeds and word colleagues) has its window inside `W`; the
principal of every shell `σ` satisfies `NestW σ.S`; a connector satisfies `NestW univ` (its top
shells are fresh, so no containment is asked of them). Opaque subtrees and residuals are not
descended (`labelingsC` makes them opaque, `escMassF` gives them `0`). -/
def NestW : Finset (Fin L) → CEx L → Prop
  | _, .tex _ => True
  | _, .leaf _ _ => True
  | _, .res .. => True
  | W, .pinch e => NestW W e
  | W, .offd e => NestW W e
  | W, .conj _ e => NestW W e
  | W, .note _ e => NestW W e
  | W, .word _ s _ sh => NestW W s ∧ ∀ k, NestW W (sh k)
  | W, .shell σ _ _ p _ _ cs => σ.S ⊆ W ∧ NestW σ.S p ∧ ∀ k, NestW Finset.univ (cs k)

theorem NestW.mono : ∀ {W W' : Finset (Fin L)} (e : CEx L), W ⊆ W' → NestW W e → NestW W' e
  | _, _, .tex _, _, _ => trivial
  | _, _, .leaf _ _, _, _ => trivial
  | _, _, .res .., _, _ => trivial
  | _, _, .pinch e, h, he => NestW.mono (W := _) e h he
  | _, _, .offd e, h, he => NestW.mono (W := _) e h he
  | _, _, .conj _ e, h, he => NestW.mono (W := _) e h he
  | _, _, .note _ e, h, he => NestW.mono (W := _) e h he
  | _, _, .word _ s _ sh, h, he => ⟨NestW.mono s h he.1, fun k => NestW.mono (sh k) h (he.2 k)⟩
  | _, _, .shell _ _ _ _ _ _ _, h, he => ⟨he.1.trans h, he.2.1, he.2.2⟩

/-- **N2, term side: under nesting the escape mass vanishes**, for every cut. The flag `fr` may
be anything if the top shells lie in `W`; with `fr = true` no containment is needed at the top. -/
theorem escMassF_eq_zero_of_nestW (cut : Note L → Bool) :
    ∀ (e : CEx L) (W W' : Finset (Fin L)) (fr : Bool), NestW W' e → (fr = true ∨ W' ⊆ W) →
      escMassF cut W fr e = 0
  | .tex _, _, _, _, _, _ => rfl
  | .leaf _ _, _, _, _, _, _ => rfl
  | .res .., _, _, _, _, _ => rfl
  | .pinch e, W, W', fr, h, hf => escMassF_eq_zero_of_nestW cut e W W' fr h hf
  | .offd e, W, W', fr, h, hf => escMassF_eq_zero_of_nestW cut e W W' fr h hf
  | .conj _ e, W, W', fr, h, hf => escMassF_eq_zero_of_nestW cut e W W' fr h hf
  | .note m e, W, W', fr, h, hf => by
      simp only [escMassF]
      split_ifs
      · rfl
      · exact escMassF_eq_zero_of_nestW cut e W W' fr h hf
  | .word _ s m sh, W, W', fr, h, hf => by
      simp only [escMassF]
      rw [escMassF_eq_zero_of_nestW cut s W W' fr h.1 hf, zero_add]
      exact Finset.sum_eq_zero fun k _ => escMassF_eq_zero_of_nestW cut (sh k) W W' fr (h.2 k) hf
  | .shell σ _ _ p n _ cs, W, W', fr, h, hf => by
      simp only [escMassF]
      have h1 : (fr || decide (QPBXTCSel.nSh cut p = 0) || decide (σ.S ⊆ W)) = true := by
        rcases hf with rfl | hW
        · simp
        · simp [h.1.trans hW]
      simp only [h1, ↓reduceIte]
      rw [escMassF_eq_zero_of_nestW cut p σ.S σ.S false h.2.1 (Or.inr subset_rfl)]
      simp only [zero_add]
      exact Finset.sum_eq_zero fun k _ =>
        escMassF_eq_zero_of_nestW cut (cs k) σ.S Finset.univ true (h.2.2 k) (Or.inl rfl)

/-! ## 2. The nesting invariant along the run -/

/-- **The invariant (N1 in the run)**: the expression of every record nests against the record's
booking sites (pending records: their base; atoms: their booking). -/
structure NInv {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, NestW (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, NestW (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q)
  atom : ∀ j, NestW (Y.st.part.phys (Y.st.atom j).book) (e.atom j)

theorem ninv_start (Y : GState L) : NInv (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

/-- The booking sites of a principal lie in each of its windows. -/
theorem phys_sub_winS (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) :
    Pt.phys B ⊆ QLWin.winS Pt B l r :=
  (QPBXBitsGeo.phys_sub_winS00 Pt B).trans (QPBXBitsGeo.winS_mono (Nat.zero_le _) (Nat.zero_le _))

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

/-- **The window of an accepted shell lies in the sites of `Σ_t`** (`Book`; `winIn_tBook`). -/
theorem sinfo_S_sub_tBook (hb : I1RPShell.Book Y) (x : Weak.AccIx P Y.st) :
    (sinfo P j Y x.1.1 x.1.2).S ⊆ Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2) :=
  QPBXTCRows.winS_sub_of_winIn (hb.ord _).1
    (QPBXTCRows.winIn_tBook hb (PX.WeakB.acc_facts P x).2)

theorem nest_cshell (hb : I1RPShell.Book Y) (h : NInv e) (x : Weak.AccIx P Y.st) :
    NestW (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)) (cshellEx P j e x) := by
  refine ⟨sinfo_S_sub_tBook P j hb x, ?_, fun k => ?_⟩
  · exact NestW.mono (e.ord x.1.1) (phys_sub_winS _ _ _ _) (h.ord x.1.1)
  · exact NestW.mono _ (Finset.subset_univ _) (h.atom _)

theorem nest_cseed (h : NInv e) (s : Weak.Seed P Y.st) :
    NestW (Y.st.part.phys (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact NestW.mono _ (Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _)) (h.ord i)

theorem phys_tBook_sub_wBook (w : Weak.Word P Y.st) (k : Fin w.1) :
    Y.st.part.phys (Weak.tBook Y.st (w.2.1.2 k).1.1 (w.2.1.2 k).1.2) ⊆
      Y.st.part.phys (Weak.wBook P Y.st w) :=
  Y.st.part.phys_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
    (fun i => Weak.tBook Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2) (Finset.mem_univ k))
    Finset.subset_union_right)

theorem phys_shell_sub_ext {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) (B : Finset (Fin Y.st.part.n))
    (k : Fin m) :
    Y.st.part.phys (Weak.tBook Y.st (w k).1.1 (w k).1.2) ⊆
      Y.st.part.phys (B ∪ Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) :=
  Y.st.part.phys_mono (Finset.Subset.trans (Finset.subset_biUnion_of_mem
    (fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) (Finset.mem_univ k)) Finset.subset_union_right)

theorem nest_cword (hb : I1RPShell.Book Y) (h : NInv e) (w : Weak.Word P Y.st) :
    NestW (Y.st.part.phys (Weak.wBook P Y.st w)) (cwordEx P j e w) := by
  refine ⟨?_, fun k => ?_⟩
  · exact NestW.mono _ (Y.st.part.phys_mono Finset.subset_union_left) (nest_cseed P j h _)
  · exact NestW.mono _ (phys_tBook_sub_wBook P w k) (nest_cshell P j hb h _)

/-- **The weak pass carries the nesting invariant.** -/
theorem ninv_pass (hb : I1RPShell.Book Y) (h : NInv e) : NInv (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact nest_cword P j hb h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact nest_cword P j hb h w.1
    · refine ⟨?_, fun k => ?_⟩
      · exact NestW.mono _ (Y.st.part.phys_mono Finset.subset_union_left) (h.pend _)
      · exact NestW.mono _ (phys_shell_sub_ext P w.shells _ k) (nest_cshell P j hb h (w.shells k))
    · refine ⟨trivial, fun k => ?_⟩
      exact NestW.mono _ (phys_shell_sub_ext P z.shells _ k) (nest_cshell P j hb h (z.shells k))
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end Pass

section Step
variable {Z : GState L} (g : GData Z) {e : CExP Z}

/-- **The gated step carries the nesting invariant** (rebooking only enlarges the sites). -/
theorem ninv_step (h : NInv e) : NInv (e.step g) where
  ord := by
    rintro (i | q)
    · exact NestW.mono _ (Partition.phys_subset_rebook Z.st.part g.part _) (h.ord i)
    · exact NestW.mono _ (Partition.phys_subset_rebook Z.st.part g.part _) (h.pend q.1)
  pend q := NestW.mono _ (Partition.phys_subset_rebook Z.st.part g.part _) (h.pend q.1)
  atom := by
    rintro (a | τ)
    · exact NestW.mono _ (Partition.phys_subset_rebook Z.st.part g.part _) (h.atom a.1)
    · exact trivial

end Step

/-- **N1 along the canonical run** (given `Book` at every state). -/
theorem ninv_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1) : ∀ j, NInv (texCAt F γ ω L j)
  | 0 => ninv_start _
  | j + 1 => ninv_step _ (ninv_pass (F.Pr γ ω) j (hb j) (ninv_texCAt F γ ω L hb j))

/-- **N1 at the root**: the root shell nests (its principal's top shells lie in the booking of the
principal, hence in the root window; connectors are opaque old subtrees). -/
theorem nestW_root (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    NestW Finset.univ (texShellAtC F γ ω L j i t) := by
  refine ⟨Finset.subset_univ _, ?_, fun _ => trivial⟩
  exact NestW.mono ((texCAt F γ ω L j).ord i) (phys_sub_winS _ _ _ _)
    ((ninv_texCAt F γ ω L hb j).ord i)

/-- **N2 in the run (general family)**: the escape mass of the root is `0` at every shell of
every state, for every cut. -/
theorem escMassF_root_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx)
    (cut : Note L → Bool) : escMassF cut ∅ true (texShellAtC F γ ω L j i t) = 0 :=
  escMassF_eq_zero_of_nestW cut _ ∅ Finset.univ true (nestW_root F γ ω L j hb i t) (Or.inl rfl)

section Legal
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **`EscMassFStmt Y 0` for every rule of a legal family.** -/
theorem escMass_zero_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (Y : YRuleC F γ) : EscMassFStmt Y 0 := by
  intro L ω j i t hf
  have hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1 := fun j =>
    QPBXTCRows.book_of_wf (QPFacts.run_inv h hf.1 L j).1.wf
  rw [escMassF_root_zero F γ ω L j hb i t, zero_mul]
  simp

end Legal

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **`EscMassFStmt Y 0` at `F3`, every rule** (in particular `QPBXTCLink.YRuleF3CO γ`). -/
theorem escMass_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) :
    EscMassFStmt Y 0 :=
  escMass_zero_of_legal (QXFinal.legal_X _ hγ) Y

theorem escMass_F3CO {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    EscMassFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 0 :=
  escMass_F3 hγ _

/-- **The repaired split at `F3` without the escape term**: L1-R, TERM-MASS-F, LIVE-MASS-R,
SEED-MASS-F and OPS-RUN give LAB-RUN-F at `Kw ≥ Ce (Kt + Kl + Ks) + Cb Ko`. -/
theorem labRunF_of_splitR0 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    {Y : YRuleC (QXFinal3.F3 P q) γ} {Ce Cb Kt Kl Ks Ko Kw : ℝ} (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb)
    (hE : EncMassRStmt Y Ce Cb) (hT : TermMassFStmt Y Kt) (hL : LiveMassRStmt Y Kl)
    (hS : SeedMassFStmt Y Ks) (hO : OpsRunStmtC Y Ko)
    (hKw : Ce * (Kt + Kl + Ks) + Cb * Ko ≤ Kw) : LabRunStmtF Y Kw :=
  labRunF_of_splitR hCe hCb hE hT hL (escMass_F3 hγ Y) hS hO (by simpa using hKw)

end F3

/-! ## 3. R6: the step's unitary changes only new cells -/

/-- **The sites a step's unitary can change lie in the cells where `T c' ≠ 1`** (from `T_supp`,
through `QPBXCarry.hCarry` at `S = {s}`). -/
theorem ndS_Tall_sub {Z : GState L} (g : GData Z) (hs : IsStrong g.toStrongData)
    (N : Finset (Fin L)) (hN : ∀ c', g.T c' ≠ 1 → g.part.cell c' ⊆ N) :
    ndS (g.Tall : Op L) ⊆ img N := by
  intro x hx
  unfold ndS at hx
  obtain ⟨s, hs', rfl⟩ := QPBXBitsGeo.mem_img'.1 hx
  obtain ⟨u, v, huv, hne⟩ := (Finset.mem_filter.1 hs').2
  refine QPBXBitsGeo.mem_img'.2 ⟨s, ?_, rfl⟩
  by_contra hsN
  have hc := QPBXCarry.hCarry L Z g hs {s} u (fun c' hc' => by
    by_contra hT
    obtain ⟨y, hy⟩ := hc'
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    exact hsN (hN c' hT (hy.2 ▸ hy.1)))
  have h1 := congrArg (fun M : Op L => M u v) hc.eq
  have hu : Agree {s} u u := fun _ _ => rfl
  have hv : ¬ Agree {s} u v := fun h => hne (h s (Finset.mem_singleton_self s)).symm
  simp only [proj, Matrix.mul_diagonal, Matrix.diagonal_mul, hu, hv, ↓reduceIte, mul_zero,
    one_mul] at h1
  exact huv h1.symm

/-- `ndS 1 = ∅`. -/
theorem ndS_one : ndS (1 : Op L) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  unfold ndS at hx
  obtain ⟨s, hs', -⟩ := QPBXBitsGeo.mem_img'.1 hx
  obtain ⟨u, v, h1, hne⟩ := (Finset.mem_filter.1 hs').2
  exact h1 (Matrix.one_apply_ne (fun h => hne (h ▸ rfl)))

private theorem ndS_ruleDataG (P : Params) (par : PP.RegParams) (D : PX.RS.Diag L)
    (gate : PX.RS.GateRule L) (pass : Pass L) (Y : GState L) (R : PP.Reg)
    (hs : IsStrong (ruleDataG P par D gate pass Y R).toStrongData) :
    ndS ((ruleDataG P par D gate pass Y R).Tall : Op L) ⊆
      img (Finset.univ.biUnion fun τ : TIdxG P par gate pass Y R =>
        (partG P par gate pass Y R).cell (tCellG P par gate pass Y R τ)) := by
  refine ndS_Tall_sub _ hs _ fun c' hT => ?_
  by_cases hex : ∃ τ : TIdxG P par gate pass Y R, tCellG P par gate pass Y R τ = c'
  · obtain ⟨τ, rfl⟩ := hex
    intro x hx
    exact Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, hx⟩
  · exact absurd (dite_eq_right_of_eq_false (eq_false hex)) hT

/-- **R6 in the run**: `ndS Tall_t ⊆ newCells t` (the step of the canonical run is `safeDataZ`:
the rule's step if gated, whose `T c'` is a rotation exactly on the cells of born tables, else the
fallback, whose `T` is `1`). -/
theorem ndS_Tall_run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L t : ℕ) :
    ndS ((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2).Tall : Op L) ⊆ img (newCells F γ ω L t) := by
  by_cases h : IsGated (F.Pr γ ω) (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L t).1 (F.runAt γ ω L t).2)
  · rw [safeDataZ_eq (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) _ _ h]
    exact ndS_ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L t).1 (F.runAt γ ω L t).2 h.strong
  · have hs : safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
        (F.runAt γ ω L t).2 = PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1) := by
      unfold safeDataZ
      simp only [h, ↓reduceIte]
    have h0 : (PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1)).Tall = 1 :=
      PX.gates_one _
    have h1 : ((PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1)).Tall : Op L) = 1 := by
      rw [h0]; rfl
    rw [hs, h1, ndS_one]
    exact Finset.empty_subset _

/-! ## 4. Deep containment: every exposed shell under a record lies in its booking -/

/-- Every exposed shell of `e`, at any depth (principals and connectors), has its window in `W`. -/
abbrev DIn (W : Finset (Fin L)) (e : CEx L) : Prop :=
  QPBXTCRows.CWin (fun σ : SInfo L => σ.S ⊆ W) e

theorem DIn.mono {W W' : Finset (Fin L)} (h : W ⊆ W') {e : CEx L} (he : DIn W e) : DIn W' e :=
  QPBXTCRows.CWin.mono (fun _ hσ => hσ.trans h) e he

/-- **The deep invariant**: every exposed shell at any depth of the expression of a record lies in
the record's booking sites (pending: base). -/
structure DInv {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, DIn (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, DIn (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q)
  atom : ∀ j, DIn (Y.st.part.phys (Y.st.atom j).book) (e.atom j)

section DPass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem deep_cshell (hb : I1RPShell.Book Y) (h : DInv e) (x : Weak.AccIx P Y.st) :
    DIn (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)) (cshellEx P j e x) := by
  refine ⟨sinfo_S_sub_tBook P j hb x, ?_, fun k => ?_⟩
  · exact DIn.mono (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook _ _ _)) (h.ord x.1.1)
  · exact DIn.mono (Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ (List.get_mem _ _)))
      (h.atom _)

theorem deep_cseed (h : DInv e) (s : Weak.Seed P Y.st) :
    DIn (Y.st.part.phys (Weak.sBook P Y.st s)) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact DIn.mono (Y.st.part.phys_mono (QUTreeWord.book_sub_base _ _)) (h.ord i)

theorem deep_cword (hb : I1RPShell.Book Y) (h : DInv e) (w : Weak.Word P Y.st) :
    DIn (Y.st.part.phys (Weak.wBook P Y.st w)) (cwordEx P j e w) := by
  refine ⟨?_, fun k => ?_⟩
  · exact DIn.mono (Y.st.part.phys_mono Finset.subset_union_left) (deep_cseed P j h _)
  · exact DIn.mono (phys_tBook_sub_wBook P w k) (deep_cshell P j hb h _)

theorem dinv_pass (hb : I1RPShell.Book Y) (h : DInv e) : DInv (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact deep_cword P j hb h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact deep_cword P j hb h w.1
    · refine ⟨?_, fun k => ?_⟩
      · exact DIn.mono (Y.st.part.phys_mono Finset.subset_union_left) (h.pend _)
      · exact DIn.mono (phys_shell_sub_ext P w.shells _ k) (deep_cshell P j hb h (w.shells k))
    · refine ⟨trivial, fun k => ?_⟩
      exact DIn.mono (phys_shell_sub_ext P z.shells _ k) (deep_cshell P j hb h (z.shells k))
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end DPass

theorem dinv_step {Z : GState L} (g : GData Z) {e : CExP Z} (h : DInv e) : DInv (e.step g) where
  ord := by
    rintro (i | q)
    · exact DIn.mono (Partition.phys_subset_rebook Z.st.part g.part _) (h.ord i)
    · exact DIn.mono (Partition.phys_subset_rebook Z.st.part g.part _) (h.pend q.1)
  pend q := DIn.mono (Partition.phys_subset_rebook Z.st.part g.part _) (h.pend q.1)
  atom := by
    rintro (a | τ)
    · exact DIn.mono (Partition.phys_subset_rebook Z.st.part g.part _) (h.atom a.1)
    · exact trivial

/-- **Deep containment along the canonical run** (given `Book` at every state). -/
theorem dinv_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1) : ∀ j, DInv (texCAt F γ ω L j)
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | j + 1 => dinv_step _ (dinv_pass (F.Pr γ ω) j (hb j) (dinv_texCAt F γ ω L hb j))

/-- **At the step `j → j+1`, the subtree under each new `conj Tall_j` node of an old record lies in
that record's booking at clock `j`** (before the step): `(texCAt (j+1)).ord (.inl i)` is
`note (conj Tall_j ((texCAt j).pass.ord i))`. -/
theorem dIn_under_conj (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1)
    (i : (gpassZ (F.Pr γ ω) (F.runAt γ ω L j).1).st.ord.idx) :
    DIn ((gpassZ (F.Pr γ ω) (F.runAt γ ω L j).1).st.part.phys
        ((gpassZ (F.Pr γ ω) (F.runAt γ ω L j).1).st.ord.entry i).book)
      (((texCAt F γ ω L j).pass (F.Pr γ ω) j).ord i) :=
  (dinv_pass (F.Pr γ ω) j (hb j) (dinv_texCAt F γ ω L hb j)).ord i

/-! ## 5. N5: the candidate functionals for the two `conj` emission rules (frozen) -/

section Cand
variable (cut : Note L → Bool)

/-- The number of runs of `N` that meet `S`. -/
def runsCnt (N S : Finset (Fin L)) : ℕ := (grp (img N) (img (S ∩ N))).card

/-- **Counting runs never exceeds paying them**: `runsCnt N S ≤ |runsMeet N S|`. -/
theorem runsCnt_le (N S : Finset (Fin L)) : runsCnt N S ≤ (runsMeet N S).card := by
  unfold runsCnt grp
  refine Finset.card_image_le.trans ?_
  have h : (img (S ∩ N)).card ≤ (S ∩ N).card :=
    Finset.card_le_card_of_surjOn (fun s : Fin L => ((s : ℕ) : ℤ)) (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := QPBXBitsGeo.mem_img'.1 hx
      exact ⟨s, hs, rfl⟩)
  exact h.trans (Finset.card_le_card (inter_sub_runsMeet N S))

/-- **Rule 2's port count** (one port per run of `N t` meeting a live window): the analogue of
`liveMassR` with each run counted once. -/
def liveRunCnt (N : ℕ → Finset (Fin L)) : Bool → ℕ → CEx L → ℕ
  | _, _, .tex _ => 0
  | _, _, .leaf _ _ => 0
  | _, _, .res _ _ _ _ _ => 0
  | fr, b, .pinch e => liveRunCnt N fr b e
  | fr, b, .offd e => liveRunCnt N fr b e
  | fr, b, .conj _ e => liveRunCnt N fr b e
  | fr, b, .note m e => if cut m then 0 else liveRunCnt N fr b e
  | fr, b, .word _ s m sh => liveRunCnt N fr b s + ∑ k : Fin m, liveRunCnt N fr b (sh k)
  | fr, b, .shell σ _ _ p n _ cs =>
      (if fr || decide (QPBXTCSel.nSh cut p = 0) then 0
        else ∑ t ∈ Finset.Ico σ.clock b, runsCnt (N t) σ.S) +
        liveRunCnt N false σ.clock p + ∑ k : Fin n, liveRunCnt N true σ.clock (cs k)

/-- **Rule 2's ports are paid by the live mass**: `liveRunCnt ≤ liveMassR`. -/
theorem liveRunCnt_le_liveMassR (N : ℕ → Finset (Fin L)) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), liveRunCnt cut N fr b e ≤ liveMassR cut N fr b e
  | _, _, .tex _ => le_rfl
  | _, _, .leaf _ _ => le_rfl
  | _, _, .res _ _ _ _ _ => le_rfl
  | fr, b, .pinch e => liveRunCnt_le_liveMassR N fr b e
  | fr, b, .offd e => liveRunCnt_le_liveMassR N fr b e
  | fr, b, .conj _ e => liveRunCnt_le_liveMassR N fr b e
  | fr, b, .note m e => by
      simp only [liveRunCnt, liveMassR]
      split_ifs
      · exact le_rfl
      · exact liveRunCnt_le_liveMassR N fr b e
  | fr, b, .word _ s m sh => by
      simp only [liveRunCnt, liveMassR]
      exact Nat.add_le_add (liveRunCnt_le_liveMassR N fr b s)
        (Finset.sum_le_sum fun k _ => liveRunCnt_le_liveMassR N fr b (sh k))
  | fr, b, .shell σ _ _ p n _ cs => by
      simp only [liveRunCnt, liveMassR]
      refine Nat.add_le_add (Nat.add_le_add ?_ (liveRunCnt_le_liveMassR N false σ.clock p))
        (Finset.sum_le_sum fun k _ => liveRunCnt_le_liveMassR N true σ.clock (cs k))
      split_ifs
      · exact le_rfl
      · exact Finset.sum_le_sum fun t _ => runsCnt_le (N t) σ.S

/-- **Rule 1's window price** (one hull port per `conj` side): every `conj T` node pays, on each
side, the hull of the changed sites `ndS T` inside the window `W` of its nearest exposed shell
(connectors restart with `W = ∅`: their charges are dropped and the fresh top shells re-target,
paid by `termMassF`). This pays the sibling gap and the `T*`-side by construction. -/
def conjHullMass : Finset (Fin L) → CEx L → ℕ
  | _, .tex _ => 0
  | _, .leaf _ _ => 0
  | _, .res _ _ _ _ _ => 0
  | W, .pinch e => conjHullMass W e
  | W, .offd e => conjHullMass W e
  | W, .conj T e => 2 * QPBXFlow.hullLen (img W ∩ ndS T) + conjHullMass W e
  | W, .note m e => if cut m then 0 else conjHullMass W e
  | W, .word _ s m sh => conjHullMass W s + ∑ k : Fin m, conjHullMass W (sh k)
  | _, .shell σ _ _ p n _ cs => conjHullMass σ.S p + ∑ k : Fin n, conjHullMass ∅ (cs k)

end Cand

section CandStmt
variable {F : RuleFam} {γ : ℝ}
open CLEx

/-- **N5 candidate (rule 1, one hull port per `conj` side), frozen, open.** The encoder inequality
with the `conj` hulls inside the nearest window paid. Stated for the existing `labF` (one hull
port per run of `ndS T`): per guide, the per-run cost is at most the one-hull cost (the groups lie
in disjoint ordered runs), so the statement for the one-hull encoder (not built) implies this one.
The escape term is kept for the term side; it is `0` in the run (`escMass_zero_of_legal`). -/
def EncMassHStmt (Y : YRuleC F γ) (Ce Cb : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF Y) L ω j i t,
        (labF (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤
          Ce * ((termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
            (liveMassR (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1)
              (texShellAtC F γ ω L j i t) : ℝ) +
            (conjHullMass (Y.cut L ω j i t) ∅ (texShellAtC F γ ω L j i t) : ℝ) +
            (escMassF (Y.cut L ω j i t) ∅ true (texShellAtC F γ ω L j i t) : ℝ) +
            (seedF (usubF (toL τ)) (toL τ) : ℝ)) +
          Cb * ((facF (toL τ) : ℝ) + 1)

/-- **The run side of the rule-1 candidate** (open; believed false in general, see the log). -/
def ConjHullMassStmt (Y : YRuleC F γ) (Kh : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (conjHullMass (Y.cut L ω j i t) ∅ (texShellAtC F γ ω L j i t) : ℝ) ≤ Kh * grade F γ ω L j i

/-- **The port count of rule 2** (one port per run of `newCells t` meeting a live window; open):
by `liveRunCnt_le_liveMassR` it follows from `LiveMassRStmt` with the same constant, but OPS needs
it far below that constant. -/
def LiveRunCntStmt (Y : YRuleC F γ) (Kr : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (liveRunCnt (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) ≤
        Kr * grade F γ ω L j i

/-- `LiveMassRStmt` at `Kl` gives the rule-2 port count at `Kl`. -/
theorem liveRunCnt_of_liveMassR {Y : YRuleC F γ} {Kl : ℝ} (h : LiveMassRStmt Y Kl) :
    LiveRunCntStmt Y Kl := fun L ω j i t hf =>
  le_trans (by exact_mod_cast liveRunCnt_le_liveMassR _ _ true (j + 1) _) (h L ω j i t hf)

end CandStmt

end QPBXEncFNest
