import imbrie.QRL6
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXBitsInv
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QUBxTree
import imbrie.QPBXTCRows
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin

/-! # QRL6A · L6a `RowClockWinR` (C_w = 10⁴): the selection bracket and the hull bounds of every tagged row

Piece L6a of `QRL6_workorder.md`. Statement: `QRL6.L6aStmt` (frozen), proved here as `QRL6A.l6a`.

**Route.** Every exposed non-root shell of a term of `ltYCx` is an exposed shell of `texCAt j`. A new invariant
`CGW` (the pattern of `QPBXTCRows.CGood`, but pointwise on tags) says every exposed shell tag `σ` satisfies
`SOW σ`: `a_{clock+1} ≤ grade < a_{clock+2}` (W1 at clock `k = j + 1`) and every row window has length
`≤ 549 · grade` (`W6ᶜ Accepted`: `|phys tBook| ≤ 183 · tGrade`, `tGrade < grade + 2 a_k ≤ 3 grade`,
`tBook` a booking so `phys tBook` is an interval, window inside the hull of `sitesN tBook`).
The row clock is the tag clock (`tagged_spec`), the unclassified rows are not thin (`clsNW_none_iff`).
No `BookHullStmt` input is needed. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3 QUBxTree QPBXTCRows

namespace QRL6A

open PP PX.FH QPBXTCCertYC QPBXTCCls QPClsWin

variable {L : ℕ}

/-! ## 1. The tag predicate -/

/-- **The row-clock window of a tag**: the selection bracket of its clock and the length bound of its windows. -/
def SOW (A : ℕ → ℕ) (σ : SInfo L) : Prop :=
  A (σ.clock + 1) ≤ σ.grade ∧ σ.grade < A (σ.clock + 2) ∧
    ∀ I ∈ σ.wins, I.hi - I.lo ≤ 549 * (σ.grade : ℤ)

/-- Every exposed shell of the expression of every record, pending record and atom satisfies `SOW`. -/
structure CGW (A : ℕ → ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, CWin (SOW A) (e.ord i)
  pend : ∀ q, CWin (SOW A) (e.pend q)
  atom : ∀ a, CWin (SOW A) (e.atom a)

theorem cgw_start (A : ℕ → ℕ) (Y : GState L) : CGW A (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (A : ℕ → ℕ) (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem cgw_shell (hx : ∀ x : Weak.AccIx P Y.st, SOW A (sinfo P j Y x.1.1 x.1.2)) (h : CGW A e)
    (x : Weak.AccIx P Y.st) : CWin (SOW A) (cshellEx P j e x) :=
  ⟨hx x, h.ord _, fun _ => h.atom _⟩

theorem cgw_seed (h : CGW A e) (s : Weak.Seed P Y.st) : CWin (SOW A) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact h.ord i

theorem cgw_word (hx : ∀ x : Weak.AccIx P Y.st, SOW A (sinfo P j Y x.1.1 x.1.2)) (h : CGW A e)
    (w : Weak.Word P Y.st) : CWin (SOW A) (cwordEx P j e w) :=
  ⟨cgw_seed A P j h _, fun _ => cgw_shell A P j hx h _⟩

theorem cgw_pass (hx : ∀ x : Weak.AccIx P Y.st, SOW A (sinfo P j Y x.1.1 x.1.2)) (h : CGW A e) :
    CGW A (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact cgw_word A P j hx h w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact cgw_word A P j hx h w.1
    · exact ⟨h.pend _, fun _ => cgw_shell A P j hx h _⟩
    · exact ⟨trivial, fun _ => cgw_shell A P j hx h _⟩
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end Pass

theorem cgw_step (A : ℕ → ℕ) {Z : GState L} (g : GData Z) {e : CExP Z} (h : CGW A e) :
    CGW A (e.step g) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (a | τ)
    · exact h.atom a.1
    · exact trivial

/-! ## 2. The tag of an accepted shell of a selected principal -/

/-- A window inside the hull of the sites of an interval booking has length `< |phys|`. -/
theorem sow_len {X : State L} {B : Finset (Fin X.part.n)} (hB : X.part.IsBooking B) {I : PP.Iv}
    (hI : QUBxRowsSrc.WinIn I (sitesN X B)) : I.hi - I.lo + 1 ≤ ((X.part.phys B).card : ℤ) := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := hI
  have hint := X.part.phys_interval hB
  have hsub : Finset.Icc a b ⊆ sitesN X B := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨s', hs', hbs⟩ := Finset.mem_image.1 hb
    obtain ⟨s, hs, has⟩ := Finset.mem_image.1 ha
    have hnL : n < L := by have := s'.2; omega
    refine Finset.mem_image.2 ⟨⟨n, hnL⟩, hint s s' ⟨n, hnL⟩ hs hs' ?_ ?_, rfl⟩
    · rw [Fin.le_def]; simp only; omega
    · rw [Fin.le_def]; simp only; omega
  have h3 := Finset.card_le_card hsub
  have h4 : (sitesN X B).card ≤ (X.part.phys B).card := Finset.card_image_le
  rw [Nat.card_Icc] at h3
  omega

/-- `tGrade ≤ grade + 2 a_k` for a shell of a selected principal. -/
theorem sow_tGrade (P : Params) {X : State L} (hP : P.Valid) (hW : J4 P X) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    Weak.tGrade P X i t ≤ (X.ord.entry i).grade + 2 * P.a X.k := by
  obtain ⟨hlo, hhi⟩ := QUBxTreeRun.mem_sel P hi
  have hres := Weak.reset_le_grade P X hP hlo
  have hconn : ∀ j ∈ t.conns, (X.atom j).grade < P.a X.k := by
    intro j hj
    obtain ⟨hp, -⟩ := (I1RPShell.mem_conn X i j).1 (PX.conns_mem ht hj)
    obtain ⟨p, x, α, I0, hk⟩ := hp
    have := hW.pos j p x α I0 hk
    simpa [Atom.grade, hk] using this
  have hlen := ShellIx.conns_length t
  have hsum : (t.conns.map fun j => (X.atom j).grade).sum ≤ 2 * P.a X.k := by
    generalize t.conns = l at hconn hlen
    match l, hconn, hlen with
    | [], _, _ => simp
    | [j], h, _ => simp; have := h j (by simp); omega
    | [j, j'], h, _ => simp; have := h j (by simp); have := h j' (by simp); omega
    | _ :: _ :: _ :: _, _, h => simp at h
  unfold Weak.tGrade
  omega

/-- **The tag of an accepted shell of a selected principal** at the run index `j` (state clock `j + 1`),
for a family with `C_ph = 183`. -/
theorem sow_of_acc (P : Params) {ω : Disorder} {Y : GState L} (hP : P.Valid)
    (hX : WellFormed P ω 0 Y.st) (j : ℕ) (hk : Y.st.k = j + 1) (hC : P.Cph = 183)
    (x : Weak.AccIx P Y.st) : SOW P.a (sinfo P j Y x.1.1 x.1.2) := by
  have hsel := QUBxTreeRun.accIx_sel P x
  have hsh := QUBxTreeRun.accIx_shells P x
  have hacc := (Finset.mem_filter.1 (QUBxTreeRun.accIx_mem P x).2).2
  obtain ⟨hlo, hhi⟩ := QUBxTreeRun.mem_sel P hsel
  have hb := QPBXTCRows.book_of_wf hX
  have hg := sow_tGrade P hP hX.j4 hsel hsh
  have hbk := (PX.WeakB.tBook_facts hP hX x).1
  refine ⟨?_, ?_, ?_⟩
  · show P.a (j + 1) ≤ _
    rw [hk] at hlo; exact hlo
  · show _ < P.a (j + 2)
    rw [hk] at hhi; exact hhi
  · intro I hI
    have hw := sow_len hbk (QPBXTCRows.win_tBook P j hb hsh I hI)
    have hc : (((Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)).card : ℕ) : ℝ) ≤
        183 * (Weak.tGrade P Y.st x.1.1 x.1.2 : ℝ) := by
      have := hacc; unfold Weak.Accepted at this; rwa [hC] at this
    have hc' : (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)).card ≤
        183 * Weak.tGrade P Y.st x.1.1 x.1.2 := by exact_mod_cast hc
    have hak : P.a Y.st.k ≤ (Y.st.ord.entry x.1.1).grade := hlo
    show I.hi - I.lo ≤ 549 * ((Y.st.ord.entry x.1.1).grade : ℤ)
    have : ((Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)).card : ℤ) ≤
        549 * ((Y.st.ord.entry x.1.1).grade : ℤ) := by
      have h5 : (Y.st.part.phys (Weak.tBook Y.st x.1.1 x.1.2)).card ≤
          549 * (Y.st.ord.entry x.1.1).grade := by omega
      exact_mod_cast h5
    omega

/-! ## 3. The invariant along the run -/

section Run
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **`CGW` along the canonical run** (`C_ph = 183` along the family). -/
theorem cgw_texCAt (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (hP : (F.Pr γ ω).Valid) (hC : (F.Pr γ ω).Cph = 183) (L : ℕ) :
    ∀ j : ℕ, CGW (F.P γ).a (texCAt F γ ω L j)
  | 0 => cgw_start _ _
  | j + 1 => by
      have ih := cgw_texCAt h hω hP hC L j
      have hinv := QPFacts.run_inv h hω L j
      exact cgw_step _ _ (cgw_pass _ (F.Pr γ ω) j
        (fun x => sow_of_acc (F.Pr γ ω) hP hinv.1.wf j (QPKeys.clock F γ ω L j) hC x) ih)

/-- **Non-root tags of a term** satisfy `SOW`. -/
theorem sow_of_tag (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (hP : (F.Pr γ ω).Valid) (hC : (F.Pr γ ω).Cph = 183)
    {cut : CutFam F γ} {L j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ) (hr : rootInfo τ ≠ some x.1) :
    SOW (F.P γ).a x.1 := by
  let root := sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t
  let inside (σ : SInfo L) := σ = root ∨ SOW (F.P γ).a σ
  have he : CWin inside (texShellAtC F γ ω L j i t) := by
    refine ⟨Or.inl rfl, ?_, fun _ => trivial⟩
    exact CWin.mono (SO := SOW (F.P γ).a) (fun σ hs => Or.inr hs) _
      ((cgw_texCAt h hω hP hC L j).ord i)
  have hall := labelingsC_all _ inside _ he τ hτ
  obtain ⟨p, hp, htag⟩ := mem_tagged hx
  have hin := (shellRows_toL _ _ inside τ hall p hp).1
  rw [htag] at hin
  rcases hin with he' | hs
  · exact absurd ((rootInfo_ltYCx hτ).trans (congrArg some he'.symm)) hr
  · exact hs

end Run

/-! ## 4. The row-level statement -/

/-- A row's active hull is at most its window length. -/
theorem hullLen_le_win (r : KRow) : QPBXTCCls.hullLen r ≤ r.I.hi - r.I.lo := by
  unfold QPBXTCCls.hullLen
  split_ifs with hn
  · have h1 := act_inIv (Finset.max'_mem _ hn)
    have h2 := act_inIv (Finset.min'_mem _ hn)
    unfold InIv at h1 h2
    omega
  · have := r.I.le
    omega

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **L6a**: `RowClockWinR` with `C_w = 10⁴`, for every pair of oracles. -/
theorem l6a (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : QRL6.L6aStmt Crec P γ KA p' := by
  intro hγ zs ps L ω j i t hf τ hτ hne x hx hr
  have h := QXFinal.legal_X P.densityBound hγ
  have hP : ((F3g Crec P QUConst.qStar).Pr γ ω).Valid :=
    SH.withRq_valid (F3g Crec P QUConst.qStar).bp h.valid
  have hC := QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω
  have hs := sow_of_tag h hf.1 hP hC hτ hx hr
  have hclk := (tagged_spec hx).1
  have hwin := (tagged_spec hx).2
  obtain ⟨h1, h2, h3⟩ := hs
  rw [← hclk] at h1 h2
  refine ⟨h1, h2, fun he => ?_⟩
  have hg := QPClsWin.gradePosR_F3g (Crec := Crec) P QUConst.qStar hγ (QRL6.cutQ Crec P γ) L ω j i t hf τ hτ hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, -, -⟩ := clsNW_none_iff.mp hn'
  have hnt := hthin x.2 (mem_rowsAt hx)
  have hact := act_ne_of_not_thin hnt
  refine ⟨hact, ?_, ?_⟩
  · unfold ThinRow at hnt
    have := not_or.mp hnt
    have h9 := not_lt.mp this.2
    change (1 / 12 : ℝ) * x.1.grade ≤ _ at h9
    linarith
  · have h4 := hullLen_le_win x.2
    have h5 := h3 x.2.I hwin
    have h6 : QPBXTCCls.hullLen x.2 ≤ 549 * (x.1.grade : ℤ) := by omega
    have h7 : ((QPBXTCCls.hullLen x.2 : ℤ) : ℝ) ≤ 549 * (x.1.grade : ℝ) := by exact_mod_cast h6
    have h8 : (0 : ℝ) ≤ x.1.grade := Nat.cast_nonneg _
    linarith

end QRL6A
