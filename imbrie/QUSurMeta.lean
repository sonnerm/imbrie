import imbrie.PPDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCdReg
import imbrie.QUGCeRoster
import imbrie.LR3bAux

/-! # QUSurMeta · the roster clauses `orig`, `pendFin`, `G4` of `QUGCdRun.ClockLoc` on the local run

Round of 2026-12-07 21:00, worker `QUSur`. Log: `imbrie/QU_SUR_log.md`.

The local run of a row (`QUGCbStmt.runLD`: history `decH r.1`, mask `maskL e r`, sample `ofBox e x`, any
rule `D`) is not `AdmC` (`QUExt.not_admC_local`), so GF's lemmas `GF.orig_wRunC`, `GF.pendFin_wRunC`,
`GF.g4_wRunC` (all under `I1Geom.Adm` of the history) do not apply as they are. What they read:

* `orig`, `pendFin`: GF's roster invariant after the pass (`GF.RunM.rosterZ`). QUGCe's
  `QUGCeRoster.runM_of_reg` carries `RunM` from GF's METADATA start and per-clock register facts; the
  register facts of the local history are QUGCd's (`QUGCdReg.cells_decH`, `clockH_decH`), (A0) is
  `QUGSep.hAL_wit`. The metadata start of the local start at the FREE mask `maskL e r` is proved here
  (`startM_free`: the metadata of the canonical start does not read the sample, `startM_omega_irrel`,
  and the mask `μ` is the mask of the unit sample `LR.omegaOfMask μ`).
* `G4`: GF's argument (`GF.g4_of`) with the roster, the schedule and the COLLAR clause of (A1): the full
  preimage of the quotient collar of `C` lies in `B`. The local register's stored cells are the
  witness's stored cells meeting `Q` (`I1HistLoc.fReg_restrict`), a sub-list; the preimage of a collar is
  monotone under removing stored cells (`preimage_filter_sub`: a finer partition has shorter collars),
  so the witness's collar clause (`GF.collar_sub_B`) gives the local one (`collar_loc`) at EVERY birth
  of the local history, the births whose guard straddles `∂Q` included. (The other parts of (A1),
  `clos` and `span`, are not used.)

Results: `startM_omega_irrel`, **`startM_free`**, **`runM_loc`** (GF's `RunM` along the local run, every
clock `≤ j + 1`, every sample and rule), **`orig_loc`**, **`pendFin_loc`**, `snapLo_filter`,
`snapHi_filter`, `stepR_mono`, `stepL_mono`, `iterR_mono`, `iterL_mono`, **`preimage_filter_sub`**,
**`collar_loc`**, `g4_of_runM` (GF's G1 from `RunM`, disjoint cells, the collar clause and the schedule;
no admissibility), **`g4_loc`**.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSur

open MBL ImbrieModel PX PX.PW PX.RS PX.FC I1OpStep I1OpRun
open QPRun QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The metadata start at a free mask -/

/-- **The metadata start does not read the sample** (as `LR.minv_omega_irrel`). -/
theorem startM_omega_irrel {P : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω ω' : Disorder}
    {o : ℤ} {plus : Config L} (h : GF.StartM P (FC.fstartY P n μ ω o L plus) I1Geom.reg0) :
    GF.StartM P (FC.fstartY P n μ ω' o L plus) I1Geom.reg0 := by
  let sO := FC.sOutYm P μ o L
  let sOr := FC.sOrigsYm P μ o L
  let P0 := Partition.single L
  have hStored : ∀ c : Fin P0.n, (false : Bool) = true →
      ∃ d ∈ (cc I1Geom.reg0).cells, P0.cell c = clip L d := h.pcoh.stored
  have hFree : ∀ c : Fin P0.n, (false : Bool) = false →
      ∃ i, P0.cell c = {i} ∧ ∀ d ∈ (cc I1Geom.reg0).cells, i ∉ clip L d := h.pcoh.free
  have hOrdAnc : ∀ i : I1YDefs.OrdIdxY sO, I1ZDefs.rlo _ i.1.2 ∈ P0.phys (SB.buf (I1ZDefs.ordRT sO i.1).visit) :=
    h.roster.st.ordAnc
  have hOrdBk : ∀ i : I1YDefs.OrdIdxY sO, P0.IsBooking (SB.buf (I1ZDefs.ordRT sO i.1).visit) :=
    h.roster.st.ordBk
  have hOrdJ3 : ∀ i : I1YDefs.OrdIdxY sO, (SB.buf (I1ZDefs.ordRT sO i.1).visit).card ≤ P.s * (I1ZDefs.ordRT sO i.1).deg :=
    h.roster.st.ordJ3
  have hOrdPos : ∀ i : I1YDefs.OrdIdxY sO, 1 ≤ (I1ZDefs.ordRT sO i.1).deg :=
    h.roster.st.ordPos
  have hPosBk : ∀ (j : (Fin L ⊕ Fin (L + 1)) ⊕ I1YDefs.PosIdxY sO) p x α I0,
      I1YDefs.kindY sO j = .pos p x α I0 → P0.IsBooking (I1YDefs.bookY sO j) :=
    h.roster.st.posBk
  have hPosJ3 : ∀ (j : (Fin L ⊕ Fin (L + 1)) ⊕ I1YDefs.PosIdxY sO) p x α I0,
      I1YDefs.kindY sO j = .pos p x α I0 → (I1YDefs.bookY sO j).card ≤ P.s * p :=
    h.roster.st.posJ3
  have hPendBk : ∀ q : I1YDefs.PendIdxY sOr, P0.IsBooking (SB.buf (I1ZDefs.pendRT sOr q.1).visit) :=
    h.roster.st.pendBk
  have hPendGF : ∀ p, Set.Finite {q : I1YDefs.PendIdxY sOr | (I1ZDefs.pendRT sOr q.1).deg = p} :=
    h.roster.st.pendGF
  have hIval : ∀ q : I1YDefs.PendIdxY sOr,
      PKOutputs.IsInterval (SB.buf (sOr.get q.1.1).seed.visit) ∧ (SB.buf (sOr.get q.1.1).seed.visit).Nonempty :=
    h.roster.p2.ival
  have hSub : ∀ q : I1YDefs.PendIdxY sOr,
      SB.buf (sOr.get q.1.1).seed.visit ⊆ P0.phys (SB.buf (I1ZDefs.pendRT sOr q.1).visit) :=
    h.roster.p2.sub
  have hAnchor : ∀ q : I1YDefs.PendIdxY sOr,
      I1ZDefs.rlo _ q.1.2.2 ∈ SB.buf (sOr.get q.1.1).seed.visit :=
    h.roster.p2.anchor
  have hNpos : ∀ q : I1YDefs.PendIdxY sOr, 1 ≤ (sOr.get q.1.1).seed.deg :=
    h.roster.p3.npos
  have hGrade : ∀ q : I1YDefs.PendIdxY sOr, (sOr.get q.1.1).seed.deg ≤ (I1ZDefs.pendRT sOr q.1).deg :=
    h.roster.p3.grade
  have hReach : ∀ q : I1YDefs.PendIdxY sOr,
      (SB.buf (I1ZDefs.pendRT sOr q.1).visit \ P0.meeting (SB.buf (sOr.get q.1.1).seed.visit)).card +
        P.s * (sOr.get q.1.1).seed.deg ≤ P.s * (I1ZDefs.pendRT sOr q.1).deg :=
    h.roster.p3.reach
  exact ⟨rfl, h.reg, ⟨hStored, hFree⟩,
    ⟨⟨hOrdAnc, hOrdBk, hOrdJ3, hOrdPos, hPosBk, hPosJ3, hPendBk, hPendGF⟩,
      ⟨hIval, hSub, hAnchor⟩, ⟨hNpos, hGrade, hReach⟩⟩⟩

/-- **The canonical start at ANY mask is a metadata start** (for the parameters of any sample's
window), from `LegalRunHyp`: the mask `μ` is the mask of the unit sample `LR.omegaOfMask μ`, where GF's
start lemma applies (`GF.startM_fstartY`). -/
theorem startM_free {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω' : Disorder) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) :
    GF.StartM (F.Pr γ ω') (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus) I1Geom.reg0 := by
  have hm : SB.mask (F.n γ) (LR.omegaOfMask μ) = μ :=
    LR.mask_omegaOfMask (F.n γ) hL.tau_pos hL.tau_le μ
  have hY := hL.hypY (LR.omegaOfMask_unit μ)
  have hY0 : FC.HypY (F.Pr γ ω') F.par (F.n γ) C (LR.omegaOfMask μ) :=
    ⟨PX.SJ.withRq_hyp F.bp (F.P γ) ω' 0 hY.hyp, hY.cpre, hY.cres⟩
  have h := GF.startM_fstartY hY0 o L plus
  rw [hm] at h
  exact startM_omega_irrel h

/-! ## 2. GF's metadata invariant along the local run -/

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **GF's metadata invariant `RunM` along the local run** (any sample `ofBox e x`, any rule `D`), at
every clock `t ≤ j + 1` of a row witness `(ω, H, μ, j)`: `QUGCeRoster.runM_of_reg` with the metadata
start at the free mask (`startM_free`), the register facts of the local history (`QUGCdReg`) and
(A0) of its records (`QUGSep.hAL_wit`). -/
theorem runM_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ) :
    ∀ t ≤ j + 1, GF.RunM par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t :=
  QUGCeRoster.runM_of_reg (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (startM_free hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)) (decH_sorted r.1)
    (QUGSep.hAL_wit hW) (j + 1) (fun t ht => QUGCdReg.cells_decH hW ht)
    (fun t ht => QUGCdReg.clockH_decH hW (by omega))

/-- **`ClockLoc.orig` on the local run** ((P2): nonempty origins after the pass), every clock
`t ≤ j + 1`, every sample and rule. -/
theorem orig_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ q, ((QUGCdStmt.passD F par' γ L e r D x t).ori q).I.Nonempty := fun q =>
  ((runM_loc hL hW D x t ht).rosterZ.p2.ival q).2

/-- **`ClockLoc.pendFin` on the local run**: finitely many nonzero pending records assigned to a birth
(an assigned record has grade `< b_k`; per-grade finiteness of the roster), every clock `t ≤ j + 1`. -/
theorem pendFin_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ τ : TIx L (birthsAt (decH r.1) t),
      {q | AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q ∧
        ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).op ≠ 0}.Finite := by
  intro τ
  have hGF := (runM_loc hL hW D x t ht).rosterZ.st.pendGF
  set Z := QUGCdStmt.passD F par' γ L e r D x t
  have hfin : {q | (Z.st.pend.entry q).grade < (F.Pr γ (ofBox e x)).b Z.st.k}.Finite := by
    have e1 : {q | (Z.st.pend.entry q).grade < (F.Pr γ (ofBox e x)).b Z.st.k} =
        ⋃ p ∈ Finset.range ((F.Pr γ (ofBox e x)).b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
      ext q
      simp
    rw [e1]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hGF p
  exact hfin.subset fun q hq => hq.1.1

end Loc

/-! ## 3. The collar clause of (A1) is monotone under removing stored cells -/

section Collar
open PP

theorem foldl_min_le_mem (l : List Iv) (x : ℤ) :
    ∀ c ∈ l, l.foldl (fun m c => min m c.lo) x ≤ c.lo := by
  induction l generalizing x with
  | nil => intro c hc; exact absurd hc List.not_mem_nil
  | cons a l ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (foldl_min_le l _).trans (min_le_right _ _)
    · exact ih _ c hc

theorem le_foldl_min (l : List Iv) (x y : ℤ) (hx : y ≤ x) (hl : ∀ c ∈ l, y ≤ c.lo) :
    y ≤ l.foldl (fun m c => min m c.lo) x := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
    exact ih _ (le_min hx (hl a List.mem_cons_self)) fun c hc => hl c (List.mem_cons_of_mem _ hc)

theorem le_foldl_max_mem (l : List Iv) (x : ℤ) :
    ∀ c ∈ l, c.hi ≤ l.foldl (fun m c => max m c.hi) x := by
  induction l generalizing x with
  | nil => intro c hc; exact absurd hc List.not_mem_nil
  | cons a l ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (le_max_right _ _).trans (le_foldl_max l _)
    · exact ih _ c hc

theorem foldl_max_le (l : List Iv) (x y : ℤ) (hx : x ≤ y) (hl : ∀ c ∈ l, c.hi ≤ y) :
    l.foldl (fun m c => max m c.hi) x ≤ y := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
    exact ih _ (max_le hx (hl a List.mem_cons_self)) fun c hc => hl c (List.mem_cons_of_mem _ hc)

/-- Fewer stored cells: the snap moves its left end to the right (or not at all). -/
theorem snapLo_sub (cells cells' : List Iv) (hsub : ∀ c ∈ cells', c ∈ cells) (I : Iv) :
    snapLo cells I ≤ snapLo cells' I := by
  unfold snapLo
  refine le_foldl_min _ _ _ (foldl_min_le _ _) fun c hc => ?_
  rw [List.mem_filter] at hc
  exact foldl_min_le_mem _ _ c (List.mem_filter.2 ⟨hsub c hc.1, hc.2⟩)

/-- Fewer stored cells: the snap moves its right end to the left (or not at all). -/
theorem snapHi_sub (cells cells' : List Iv) (hsub : ∀ c ∈ cells', c ∈ cells) (I : Iv) :
    snapHi cells' I ≤ snapHi cells I := by
  unfold snapHi
  refine foldl_max_le _ _ _ (le_foldl_max _ _) fun c hc => ?_
  rw [List.mem_filter] at hc
  exact le_foldl_max_mem _ _ c (List.mem_filter.2 ⟨hsub c hc.1, hc.2⟩)

/-- A stored cell containing `h + 1`: one step to the right ends at its right end. -/
theorem stepR_of_mem {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {c : Iv}
    (hc : c ∈ cells) {h : ℤ} (h1 : c.lo ≤ h + 1) (h2 : h + 1 ≤ c.hi) : stepR cells h = c.hi := by
  unfold stepR
  split
  · rename_i c0 hc0
    have hm := List.find?_some hc0
    simp only [decide_eq_true_eq] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hc0m := List.mem_of_find?_eq_some hc0
    have : c0 = c := QUGCeRoster.eq_of_meets hd hc0m hc ⟨by omega, by omega⟩
    rw [this]
  · rename_i hn
    exfalso
    have := List.find?_eq_none.1 hn c hc
    simp only [decide_eq_true_eq, not_and] at this
    exact this h1 h2

theorem stepL_of_mem {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {c : Iv}
    (hc : c ∈ cells) {l : ℤ} (h1 : c.lo ≤ l - 1) (h2 : l - 1 ≤ c.hi) : stepL cells l = c.lo := by
  unfold stepL
  split
  · rename_i c0 hc0
    have hm := List.find?_some hc0
    simp only [decide_eq_true_eq] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hc0m := List.mem_of_find?_eq_some hc0
    have : c0 = c := QUGCeRoster.eq_of_meets hd hc0m hc ⟨by omega, by omega⟩
    rw [this]
  · rename_i hn
    exfalso
    have := List.find?_eq_none.1 hn c hc
    simp only [decide_eq_true_eq, not_and] at this
    exact this h1 h2

/-- **One step to the right is monotone**, from a sub-list of pairwise disjoint stored cells to the
full list. -/
theorem stepR_mono {cells cells' : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) {h' h : ℤ} (hh : h' ≤ h) : stepR cells' h' ≤ stepR cells h := by
  have hgt := stepR_gt cells h
  conv_lhs => unfold stepR
  split
  · rename_i c' hc'
    have hm := List.find?_some hc'
    simp only [decide_eq_true_eq] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hc'm := hsub c' (List.mem_of_find?_eq_some hc')
    by_cases hle : c'.hi ≤ h
    · omega
    · rw [stepR_of_mem hd hc'm (h := h) (by omega) (by omega)]
  · omega

theorem stepL_mono {cells cells' : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) {l l' : ℤ} (hl : l ≤ l') : stepL cells l ≤ stepL cells' l' := by
  have hlt := stepL_lt cells l
  conv_rhs => unfold stepL
  split
  · rename_i c' hc'
    have hm := List.find?_some hc'
    simp only [decide_eq_true_eq] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hc'm := hsub c' (List.mem_of_find?_eq_some hc')
    by_cases hle : l ≤ c'.lo
    · omega
    · rw [stepL_of_mem hd hc'm (l := l) (by omega) (by omega)]
  · omega

theorem iterR_mono {cells cells' : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) (d : ℕ) :
    ∀ {h' h : ℤ}, h' ≤ h → iterR cells' d h' ≤ iterR cells d h := by
  induction d with
  | zero => intro h' h hh; exact hh
  | succ d ih => intro h' h hh; exact ih (stepR_mono hd hsub hh)

theorem iterL_mono {cells cells' : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) (d : ℕ) :
    ∀ {l l' : ℤ}, l ≤ l' → iterL cells d l ≤ iterL cells' d l' := by
  induction d with
  | zero => intro l l' hl; exact hl
  | succ d ih => intro l l' hl; exact ih (stepL_mono hd hsub hl)

/-- **The full preimage of a quotient collar shrinks when stored cells are removed** (a finer partition
has shorter collars): for a sub-list of a list of pairwise disjoint stored cells. -/
theorem preimage_sub {cells cells' : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) (I : Iv) (d : ℕ) :
    (preimage cells' I d).Sub (preimage cells I d) :=
  ⟨iterL_mono hd hsub d (snapLo_sub cells cells' hsub I),
    iterR_mono hd hsub d (snapHi_sub cells cells' hsub I)⟩

theorem preimage_filter_sub {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (p : Iv → Bool) (I : Iv) (d : ℕ) : (preimage (cells.filter p) I d).Sub (preimage cells I d) :=
  preimage_sub hd (fun _ hc => List.mem_of_mem_filter hc) I d

end Collar

/-! ## 4. (G4) on the local run -/

section G4
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **GF's G1 (`GF.g4_wRunC`) without admissibility**: at a clock where GF's metadata invariant holds,
the stored cells of the register are disjoint, and every birth of the clock has the collar clause of
(A1) in the run's register, the base of a pending record assigned to a birth lies in its `B`. -/
theorem g4_of_runM (hS : Sched W.P W.par) {j : ℕ} (hM : GF.RunM par W D ω o Y0 F0 H j)
    (hd : (wRunC par W D ω o Y0 F0 H j).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hcol : ∀ τ : TIx L (birthsAt H j),
      (PP.preimage (wRunC par W D ω o Y0 F0 H j).F.cells (tC τ) (W.par.cfg j).collar).Sub (tB τ)) :
    ∀ (τ : TIx L (birthsAt H j)) (q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx),
      AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tC τ) q →
        (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
            ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (tB τ) := by
  intro τ q hq
  obtain ⟨hgr, -, hIC⟩ := hq
  have hPC : PCoh (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F :=
    ⟨hM.pcoh.stored, hM.pcoh.free⟩
  refine GF.g4_of hPC hd hM.rosterZ (tC τ) (tB τ) _ (hcol τ) q hIC ?_
  have hreach := hM.rosterZ.p3.reach q
  have hs3 : W.P.s = 3 := hS.s
  have hZk : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k = j + 1 := hM.k
  have hb : W.P.b (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k = W.par.a (j + 2) := by
    rw [hZk]; exact hS.a (j + 2)
  rw [hb] at hgr
  rw [hs3] at hreach
  have hcol3 : 3 * W.par.a (j + 2) ≤ (W.par.cfg j).collar := by
    show 3 * W.par.a (j + 2) ≤ ⌈W.par.K0 * (W.par.a (j + 1) : ℝ)⌉₊
    have hK0 := W.par.K0_ge
    have hr := W.par.hi_ratio (j + 1)
    have ha : (0 : ℝ) ≤ W.par.a (j + 1) := Nat.cast_nonneg _
    have hK3 : (3 : ℝ) * W.par.qp ≤ W.par.K0 := by
      have hsc : ((PP.sCells : ℕ) : ℝ) = 3 := by show ((3 : ℕ) : ℝ) = 3; exact Nat.cast_ofNat
      rw [hsc] at hK0
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg 2)) hK0
    have h1 : ((3 * W.par.a (j + 2) : ℕ) : ℝ) ≤ W.par.K0 * (W.par.a (j + 1) : ℝ) := by
      push_cast
      calc (3 : ℝ) * (W.par.a (j + 2) : ℝ)
          ≤ 3 * (W.par.qp * (W.par.a (j + 1) : ℝ)) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg 3)
        _ = (3 * W.par.qp) * (W.par.a (j + 1) : ℝ) := (mul_assoc _ _ _).symm
        _ ≤ W.par.K0 * (W.par.a (j + 1) : ℝ) := mul_le_mul_of_nonneg_right hK3 ha
    exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

end G4

section G4Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The collar clause of (A1) at every birth of the local history**, in the local register: the local
stored cells are the witness's stored cells meeting `Q` (`I1HistLoc.fReg_restrict`), and the preimage of
a collar shrinks when stored cells are removed (`preimage_filter_sub`), so the witness's clause
(`GF.collar_sub_B`) gives it. Every clock `t ≤ j + 1`; births whose guard straddles `∂Q` included. -/
theorem collar_loc (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1)
    (τ : TIx L (birthsAt (decH r.1) t)) :
    (PP.preimage (I1Geom.fReg F.par (decH r.1) t).cells (tC τ) (F.par.cfg t).collar).Sub (tB τ) := by
  have hA := QUGSep.admG_wit hW
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := decH r.1) τ
  have hC : tC τ = β.C := by
    show ((birthsAt (decH r.1) t).get τ.1).1 = β.C
    rw [he]
  have hB : tB τ = β.B := by
    show ((birthsAt (decH r.1) t).get τ.1).2.1 = β.B
    rw [he]
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hcol := GF.collar_sub_B hA hβH
  rw [hk] at hcol
  rw [hC, hB, QUGCdReg.fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).2]
  exact PP.A2.sub_trans (preimage_filter_sub (I1Geom.fwf hA t).cells_disjoint _ _ _) hcol

/-- **`ClockLoc.G4` on the local run** (the base of a pending record assigned to a birth lies in its
`B`), every clock `t ≤ j`, every sample and rule. -/
theorem g4_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j) :
    ∀ (τ : TIx L (birthsAt (decH r.1) t)) (q : (QUGCdStmt.passD F par' γ L e r D x t).st.pend.idx),
      AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q →
      (QUGCdStmt.passD F par' γ L e r D x t).st.part.phys
        ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).base ⊆ clip L (tB τ) := by
  have hM := runM_loc hL hW D x t (by omega)
  have hF : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t := hM.F
  refine g4_of_runM (W := QPT1Def.WT F par' γ (ofBox e x)) (PX.SJ.withRq_sched F.bp (F.P γ) (ofBox e x) 0 hL.sched)
    hM ?_ ?_
  · show (QUGCbStmt.runLD F par' γ L e r D x t).F.cells.Pairwise _
    rw [hF]
    exact QUGCdReg.cells_decH hW (by omega)
  · intro τ
    show (PP.preimage (QUGCbStmt.runLD F par' γ L e r D x t).F.cells (tC τ) (F.par.cfg t).collar).Sub _
    rw [hF]
    exact collar_loc hW (by omega) τ

end G4Loc

end QUSur
