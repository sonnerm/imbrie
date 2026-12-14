import imbrie.QPLiveMRed
import imbrie.QPBXBitsInv
import imbrie.QPBXTCLinkF3
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC

/-! # QPLiveMChron · LIVE-MASS-R: the chronology `LiveChronR` and the root window `RootWinR`

Roadmap leaf M2, log `QP_LIVEM_log.md` (section CHRON). No existing file is edited.

* §1 **Clocks** (Dan's L3, weak form). `ClkLt k e`: every shell occurring in `e` (cut or not,
  under `res` or not) has clock `< k`. Every index of `texCW j` has `ClkLt j` (`clkP_texCW`):
  the start has no shell, the pass at run index `j` makes shells `sinfo P j …` (clock `j`) over
  expressions of `texCW j`, the step only conjugates and adds table leaves. The live list of an
  expression with `ClkLt k` entered with `b ≤ k` has every `b`-entry `≤ k` (`liveList_le`).
  The root has clock `j`, principal `.offd ((texCAt …).ord i)`, opaque connectors, so
  **`liveChronR`**: `LiveChronR Y` for every `Y` (no hypothesis), and `liveChronR_F3O` at
  `YRuleF3CO γ`.
* §2 **The root window** at `F3`. The window `σ.S = winS part book (dl t) (dr t)` lies in the
  physical interval `I(Σ_t)` of the shell booking (`QPBXBitsInv.winS_sub_tBook`), `|I(Σ_t)| ≤
  183 p_t` (`Weak.Accepted`, `C_ph = 183`), `p_t = reset + Σ_conn grades ≤ n + 2 a_k − 1`
  (`reset ≤ n`, connectors `< a_k`), `a_k = a_{j+1} ≤ n` (`scale_le_grade`). So the hull of the
  window is `≤ 549 n`: **`rootWinR_F3_549`**, **`rootWinR_F3`** (`Cu = 10^6`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT

namespace QPLiveM

open QPBXTC

/-! ## 1. Clocks -/

section Clock
variable {L : ℕ}

/-- Every shell occurring in the expression has clock `< k`. -/
def ClkLt (k : ℕ) : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .pinch e => ClkLt k e
  | .offd e => ClkLt k e
  | .res _ e n sh _ => ClkLt k e ∧ ∀ m : Fin n, ClkLt k (sh m)
  | .conj _ e => ClkLt k e
  | .word _ s m sh => ClkLt k s ∧ ∀ l : Fin m, ClkLt k (sh l)
  | .shell σ _ _ p n _ cs => σ.clock < k ∧ ClkLt k p ∧ ∀ l : Fin n, ClkLt k (cs l)
  | .note _ e => ClkLt k e

theorem ClkLt.mono {k k' : ℕ} (hk : k ≤ k') : ∀ {e : CEx L}, ClkLt k e → ClkLt k' e
  | .tex _, _ => trivial
  | .leaf _ _, _ => trivial
  | .pinch e, h => ClkLt.mono hk (e := e) h
  | .offd e, h => ClkLt.mono hk (e := e) h
  | .res _ e _ sh _, h => ⟨ClkLt.mono hk (e := e) h.1, fun m => ClkLt.mono hk (e := sh m) (h.2 m)⟩
  | .conj _ e, h => ClkLt.mono hk (e := e) h
  | .word _ s _ sh, h => ⟨ClkLt.mono hk (e := s) h.1, fun l => ClkLt.mono hk (e := sh l) (h.2 l)⟩
  | .shell _ _ _ p _ _ cs, h =>
      ⟨lt_of_lt_of_le h.1 hk, ClkLt.mono hk (e := p) h.2.1,
        fun l => ClkLt.mono hk (e := cs l) (h.2.2 l)⟩
  | .note _ e, h => ClkLt.mono hk (e := e) h

/-- **The live entries end by `k`.** -/
theorem liveList_le (cut : Note L → Bool) (k : ℕ) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), ClkLt k e → b ≤ k →
      ∀ x ∈ liveList cut fr b e, x.2.2 ≤ k
  | _, _, .tex _, _, _ => by simp [liveList]
  | _, _, .leaf _ _, _, _ => by simp [liveList]
  | _, _, .res _ _ _ _ _, _, _ => by simp [liveList]
  | fr, b, .pinch e, h, hb => liveList_le cut k fr b e h hb
  | fr, b, .offd e, h, hb => liveList_le cut k fr b e h hb
  | fr, b, .conj _ e, h, hb => liveList_le cut k fr b e h hb
  | fr, b, .note m e, h, hb => by
      intro x hx
      simp only [liveList] at hx
      split_ifs at hx
      · simp at hx
      · exact liveList_le cut k fr b e h hb x hx
  | fr, b, .word _ s m sh, h, hb => by
      intro x hx
      simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with hx | ⟨l, ⟨r, rfl⟩, hx⟩
      · exact liveList_le cut k fr b s h.1 hb x hx
      · exact liveList_le cut k fr b (sh r) (h.2 r) hb x hx
  | fr, b, .shell σ _ _ p n _ cs, h, hb => by
      intro x hx
      simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with (hx | hx) | ⟨l, ⟨r, rfl⟩, hx⟩
      · split_ifs at hx
        · simp at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hb
      · exact liveList_le cut k false σ.clock p h.2.1 h.1.le x hx
      · exact liveList_le cut k true σ.clock (cs r) (h.2.2 r) h.1.le x hx

/-- Every index of a connector-exposing ledger has clocks `< k`. -/
structure ClkP {Y : GState L} (e : CExP Y) (k : ℕ) : Prop where
  ord : ∀ i, ClkLt k (e.ord i)
  pend : ∀ q, ClkLt k (e.pend q)
  atom : ∀ a, ClkLt k (e.atom a)

theorem ClkP.mono {Y : GState L} {e : CExP Y} {k k' : ℕ} (h : ClkP e k) (hk : k ≤ k') :
    ClkP e k' :=
  ⟨fun i => (h.ord i).mono hk, fun q => (h.pend q).mono hk, fun a => (h.atom a).mono hk⟩

theorem clkP_start (Y : GState L) (k : ℕ) : ClkP (CExP.start Y) k :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem clk_cshExC (h : ClkP e j) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    ClkLt (j + 1) (cshExC P j e c i t) :=
  ⟨Nat.lt_succ_self j, (h.ord i).mono (Nat.le_succ j), fun _ => (h.atom _).mono (Nat.le_succ j)⟩

theorem clk_cshellEx (h : ClkP e j) (x : Weak.AccIx P Y.st) :
    ClkLt (j + 1) (cshellEx P j e x) :=
  clk_cshExC P j h _ _ _

theorem clk_cresEx (h : ClkP e j) (i : Y.st.ord.idx) : ClkLt (j + 1) (cresEx P j e i) :=
  ⟨(h.ord i).mono (Nat.le_succ j), fun _ => clk_cshExC P j h _ _ _⟩

theorem clk_cseedEx (h : ClkP e j) (s : Weak.Seed P Y.st) : ClkLt (j + 1) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have h0 := (h.ord i).mono (Nat.le_succ j)
  cases κ
  · exact h0
  · exact h0
  · exact h0
  · exact clk_cresEx P j h i
  · exact h0

theorem clk_cwordEx (h : ClkP e j) (w : Weak.Word P Y.st) : ClkLt (j + 1) (cwordEx P j e w) :=
  ⟨clk_cseedEx P j h _, fun _ => clk_cshellEx P j h _⟩

theorem clkP_pass (h : ClkP e j) : ClkP (e.pass P j) (j + 1) := by
  have h1 := h.mono (Nat.le_succ j)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show ClkLt (j + 1) (cexPassOrd P j e x)
    rcases x with i | w
    · exact h1.ord _
    · exact clk_cwordEx P j h _
  · show ClkLt (j + 1) (cexPassPend P j e x)
    rcases x with ((q | i | w | w) | z)
    · exact h1.pend _
    · exact clk_cresEx P j h _
    · exact clk_cwordEx P j h _
    · exact ⟨h1.pend _, fun _ => clk_cshellEx P j h _⟩
    · exact ⟨clk_cresEx P j h _, fun _ => clk_cshellEx P j h _⟩
  · show ClkLt (j + 1) (cexPassAtom P e x)
    rcases x with a | i
    · exact h1.atom _
    · exact h1.ord _

end Pass

theorem clkP_step {Z : GState L} {e : CExP Z} (g : GData Z) {k : ℕ} (h : ClkP e k) :
    ClkP (e.step g) k := by
  refine ⟨fun x => ?_, fun q => h.pend q.1, fun x => ?_⟩
  · show ClkLt k (cexStepOrd e g x)
    rcases x with i | q
    · exact h.ord i
    · exact h.pend q.1
  · show ClkLt k (cexStepAtom e g x)
    rcases x with a | τ
    · exact h.atom a.1
    · trivial

/-- **Dan's L3**: every shell of the transport after `j` steps has clock `< j`. -/
theorem clkP_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) : ∀ j : ℕ, ClkP (texCW P par D gate Y0 R0 j) j
  | 0 => clkP_start _ _
  | j + 1 => clkP_step _ (clkP_pass P j (clkP_texCW P par D gate Y0 R0 j))

theorem clkP_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    ClkP (texCAt F γ ω L j) j :=
  clkP_texCW _ _ _ _ _ _ j

end Clock

variable {F : RuleFam} {γ : ℝ}

/-- **`LiveChronR` (L3, weak form) for every rule `Y`**, no hypothesis (not even `CapFail`). -/
theorem liveChronR (Y : YRuleC F γ) : LiveChronR Y := by
  intro L ω j i t _ x hx
  unfold lstAt texShellAtC rootC at hx
  simp only [liveList, Bool.true_or, ite_true, List.nil_append, List.mem_append, List.mem_flatten,
    List.mem_ofFn] at hx
  rcases hx with hx | ⟨l, ⟨r, rfl⟩, hx⟩
  · exact liveList_le _ j false j _ ((clkP_texCAt F γ ω L j).ord i) le_rfl x hx
  · simp at hx

theorem liveChronR_F3O {P : DisorderLaw} {q : QXFinal3.Par} (γ : ℝ) :
    LiveChronR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) :=
  liveChronR _

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem rootWinR_F3_549 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    RootWinR (QXFinal3.F3 P q) γ 549 := by
  intro L ω j i t hf
  let F := QXFinal3.F3 P q
  let X := St F γ ω L j
  let A := F.Pr γ ω
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hf.1 L j
  have hP : A.Valid := SH.withRq_valid F.bp h.valid
  have hb := QPBXTCRows.book_of_wf hX
  have ht := (Finset.mem_filter.1 hf.2.2.2.2.1).1
  have ha := (Finset.mem_filter.1 hf.2.2.2.2.1).2
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key F γ ω L j i) = (F.P γ).a (j + 1) := rfl
  rw [he, h.sched.a] at hgr
  have hk : X.k = j + 1 := QPKeys.clock F γ ω L j
  have hscale : A.a X.k ≤ (X.ord.entry i).grade := by
    rw [hk]
    exact hgr
  have hreset := Weak.reset_le_grade A X hP hscale
  have hconn : ∀ a ∈ t.conns, (X.atom a).grade < A.a X.k := by
    intro a ha'
    obtain ⟨hp, -⟩ := (I1RPShell.mem_conn X i a).1 (PX.conns_mem ht ha')
    obtain ⟨p, x, α, I0, hp⟩ := hp
    have hh := hX.j4.pos a p x α I0 hp
    simpa [Atom.grade, hp] using hh
  have hlen := ShellIx.conns_length t
  have hsum : (t.conns.map fun a => (X.atom a).grade).sum ≤ 2 * A.a X.k := by
    generalize t.conns = l at hconn hlen
    match l, hconn, hlen with
    | [], _, _ => simp
    | [a], hc, _ => simp; have := hc a (by simp); omega
    | [a, b], hc, _ => simp; have := hc a (by simp); have := hc b (by simp); omega
    | _ :: _ :: _ :: _, _, hh => simp at hh
  have hp : Weak.tGrade A X i t ≤ 3 * grade F γ ω L j i := by
    unfold Weak.tGrade
    change _ ≤ 3 * (X.ord.entry i).grade
    omega
  have hcard : (X.part.phys (Weak.tBook X i t)).card ≤ 183 * Weak.tGrade A X i t := by
    have hh : ((X.part.phys (Weak.tBook X i t)).card : ℝ) ≤
        183 * (Weak.tGrade A X i t : ℝ) := by
      unfold Weak.Accepted at ha
      simpa [A, F, QPBXBitsInv.F3_Cph] using ha
    exact_mod_cast hh
  have hbk := hb.ord i
  have hpos := hb.pos
  have hne0 : (QLWin.winS X.part (X.ord.entry i).book 0 0).Nonempty :=
    (X.part.phys_nonempty hbk.1).mono (QPBXBitsGeo.phys_sub_winS00 _ _)
  have hne := (QPBXBitsGeo.sinfo_rows A j (F.runAt γ ω L j).1 i t hne0).1
  have hsub := QPBXBitsInv.winS_sub_tBook hbk hpos ht
  have hTB := I1MSupp.tBook_booking hbk (fun a ha' => (hpos a ha').2) ht
  have hHull := QPBXBitsInv.hull_le_of_interval (X.part.phys_interval hTB) hcard hne hsub
  have hEq : (QPBXT.ivOf (sinfo A j (F.runAt γ ω L j).1 i t).S).len ≤
      QPBXFlow.hullLen (QPBXT.img (sinfo A j (F.runAt γ ω L j).1 i t).S) := by
    have hi := QPBXBitsGeo.ivOf_in hne (Finset.Subset.refl _)
    have hh := QPBXBitsGeo.hullLen_eq hne
    unfold PP.Iv.len
    omega

  change ((QPBXT.ivOf (sinfo A j (F.runAt γ ω L j).1 i t).S).len : ℝ) ≤ _
  have hh : QPBXFlow.hullLen (QPBXT.img (sinfo A j (F.runAt γ ω L j).1 i t).S) ≤
      549 * grade F γ ω L j i := by omega
  have hc := hEq.trans hh
  exact_mod_cast hc

theorem rootWinR_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    RootWinR (QXFinal3.F3 P q) γ (10 ^ 6) := by
  intro L ω j i t hf
  have h := rootWinR_F3_549 hγ L ω j i t hf
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  nlinarith

end F3

end QPLiveM

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPLiveM
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTC
variable {F : RuleFam} {γ : ℝ}
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem rootWinR_F3_549g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    RootWinR (QXFinal3.F3g Crec P q) γ 549 := by
  intro L ω j i t hf
  let F := (QXFinal3.F3g Crec) P q
  let X := St F γ ω L j
  let A := F.Pr γ ω
  have h := QXFinal.legal_X P.densityBound hγ
  have hX := QUWt.wf_runAt h hf.1 L j
  have hP : A.Valid := SH.withRq_valid F.bp h.valid
  have hb := QPBXTCRows.book_of_wf hX
  have ht := (Finset.mem_filter.1 hf.2.2.2.2.1).1
  have ha := (Finset.mem_filter.1 hf.2.2.2.2.1).2
  have hgr := scale_le_grade h hf.1 hf.2.2.1
  have he : CD.scale (key F γ ω L j i) = (F.P γ).a (j + 1) := rfl
  rw [he, h.sched.a] at hgr
  have hk : X.k = j + 1 := QPKeys.clock F γ ω L j
  have hscale : A.a X.k ≤ (X.ord.entry i).grade := by
    rw [hk]
    exact hgr
  have hreset := Weak.reset_le_grade A X hP hscale
  have hconn : ∀ a ∈ t.conns, (X.atom a).grade < A.a X.k := by
    intro a ha'
    obtain ⟨hp, -⟩ := (I1RPShell.mem_conn X i a).1 (PX.conns_mem ht ha')
    obtain ⟨p, x, α, I0, hp⟩ := hp
    have hh := hX.j4.pos a p x α I0 hp
    simpa [Atom.grade, hp] using hh
  have hlen := ShellIx.conns_length t
  have hsum : (t.conns.map fun a => (X.atom a).grade).sum ≤ 2 * A.a X.k := by
    generalize t.conns = l at hconn hlen
    match l, hconn, hlen with
    | [], _, _ => simp
    | [a], hc, _ => simp; have := hc a (by simp); omega
    | [a, b], hc, _ => simp; have := hc a (by simp); have := hc b (by simp); omega
    | _ :: _ :: _ :: _, _, hh => simp at hh
  have hp : Weak.tGrade A X i t ≤ 3 * grade F γ ω L j i := by
    unfold Weak.tGrade
    change _ ≤ 3 * (X.ord.entry i).grade
    omega
  have hcard : (X.part.phys (Weak.tBook X i t)).card ≤ 183 * Weak.tGrade A X i t := by
    have hh : ((X.part.phys (Weak.tBook X i t)).card : ℝ) ≤
        183 * (Weak.tGrade A X i t : ℝ) := by
      unfold Weak.Accepted at ha
      simpa [A, F, (QPBXBitsInv.F3_Cphg (Crec := Crec))] using ha
    exact_mod_cast hh
  have hbk := hb.ord i
  have hpos := hb.pos
  have hne0 : (QLWin.winS X.part (X.ord.entry i).book 0 0).Nonempty :=
    (X.part.phys_nonempty hbk.1).mono (QPBXBitsGeo.phys_sub_winS00 _ _)
  have hne := (QPBXBitsGeo.sinfo_rows A j (F.runAt γ ω L j).1 i t hne0).1
  have hsub := QPBXBitsInv.winS_sub_tBook hbk hpos ht
  have hTB := I1MSupp.tBook_booking hbk (fun a ha' => (hpos a ha').2) ht
  have hHull := QPBXBitsInv.hull_le_of_interval (X.part.phys_interval hTB) hcard hne hsub
  have hEq : (QPBXT.ivOf (sinfo A j (F.runAt γ ω L j).1 i t).S).len ≤
      QPBXFlow.hullLen (QPBXT.img (sinfo A j (F.runAt γ ω L j).1 i t).S) := by
    have hi := QPBXBitsGeo.ivOf_in hne (Finset.Subset.refl _)
    have hh := QPBXBitsGeo.hullLen_eq hne
    unfold PP.Iv.len
    omega

  change ((QPBXT.ivOf (sinfo A j (F.runAt γ ω L j).1 i t).S).len : ℝ) ≤ _
  have hh : QPBXFlow.hullLen (QPBXT.img (sinfo A j (F.runAt γ ω L j).1 i t).S) ≤
      549 * grade F γ ω L j i := by omega
  have hc := hEq.trans hh
  exact_mod_cast hc

end QPLiveM
