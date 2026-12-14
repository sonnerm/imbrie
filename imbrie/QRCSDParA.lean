import imbrie.QRCSDParPf
import imbrie.QUSurMeta

/-! Job L scratch: the legality clauses of a replayed history, the `KeepOff` statement, and G4 along the filtered
run at a legal history. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRJobL

open MBL ImbrieModel PX PX.PW PX.RS I1WRun QRCSPar I1OpStep QRCSD
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **Legality of a (replayed) history for the run `RunC`, up to clock `N`**: register facts only (no value, no
gate, no guard oracle, no `Clos` equality). -/
structure RunLegal (W : WPar) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L)
    (H : I1Hist.Hist) (N : ℕ) : Prop where
  valid : W.P.Valid
  sched : Sched W.P W.par
  start : PX.GF.StartM W.P (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0
  sorted : H.Pairwise (fun β β' => β.k ≤ β'.k)
  a0 : ∀ β ∈ H, β.C.Sub β.B ∧ β.B.Sub β.S
  cells : ∀ j ≤ N + 1, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  clock : ∀ j ≤ N, I1TStep.ClockH (I1Geom.fReg W.par H j) (I1OpRun.birthsAt H j)
  collar : ∀ j ≤ N, ∀ τ : TIx L (I1OpRun.birthsAt H j),
    (PP.preimage (I1Geom.fReg W.par H j).cells (tC τ) (W.par.cfg j).collar).Sub (tB τ)

/-! ## G4 along the filtered run at a legal history -/

section G4F
open PX.GF I1OpRun

theorem roster_setPend {P : Params} {Z : GState L} (A : Z.st.pend.idx → Op L) (h : Roster P Z) :
    Roster P (QPFRowRing.setPend Z A) :=
  ⟨⟨h.st.ordAnc, h.st.ordBk, h.st.ordJ3, h.st.ordPos, h.st.posBk, h.st.posJ3, h.st.pendBk, h.st.pendGF⟩,
    ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩, ⟨h.p3.npos, h.p3.grade, h.p3.reach⟩⟩

theorem pendZR_roster {fl : ℕ → GState L → GState L} (hfl : PendZR fl) {P : Params} (k : ℕ) {Z : GState L}
    (h : Roster P Z) : Roster P (fl k Z) := by
  obtain ⟨c, hc⟩ := hfl k Z
  rw [hc]
  exact roster_setPend _ h

theorem pendZR_clock {fl : ℕ → GState L → GState L} (hfl : PendZR fl) (k : ℕ) (Z : GState L) :
    (fl k Z).st.k = Z.st.k := by
  obtain ⟨c, hc⟩ := hfl k Z
  rw [hc]
  rfl

theorem pendZR_partOK {fl : ℕ → GState L → GState L} (hfl : PendZR fl) (k : ℕ) {Z : GState L} {F : PP.Reg}
    (h : I1TAdm.PartOK Z.st F) : I1TAdm.PartOK (fl k Z).st F := by
  obtain ⟨c, hc⟩ := hfl k Z
  rw [hc]
  exact fun c' => h c'

theorem pendZR_pcoh {fl : ℕ → GState L → GState L} (hfl : PendZR fl) (k : ℕ) {Z : GState L} {F : PP.Reg}
    (h : PCoh Z.st F) : PCoh (fl k Z).st F := by
  obtain ⟨c, hc⟩ := hfl k Z
  rw [hc]
  exact ⟨h.stored, h.free⟩

variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {n : Numerics} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ}
  {plus : Config L} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- The filtered pass state of clock `j`. -/
abbrev ZS (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L) (j : ℕ) : GState L :=
  QPS6eIv.zS par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl j

/-- **GF's metadata invariant along the filtered run.** -/
structure RunMF (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L) (j : ℕ) : Prop where
  k : (RunC par W D n μ ω o plus H fl j).Y.st.k = j + 1
  F : (RunC par W D n μ ω o plus H fl j).F = I1Geom.fReg W.par H j
  pcoh : PCoh (RunC par W D n μ ω o plus H fl j).Y.st (RunC par W D n μ ω o plus H fl j).F
  roster : Roster W.P (RunC par W D n μ ω o plus H fl j).Y
  rosterZ : Roster W.P (ZS par W D n μ ω o plus H fl j)

theorem runMF (hfl : PendZR fl) {N : ℕ} (hL : RunLegal W n μ ω o plus H N) :
    ∀ j ≤ N, RunMF par W D n μ ω o plus H fl j := by
  have hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k := pendZR_clock hfl
  have hkF := fun j => kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o)
    (Y0 := FC.fstartY W.P n μ ω o L plus) (F0 := I1Geom.reg0) (H := H) hL.start.k hL.start.reg hL.sorted j
  have hclk : ∀ j, (RunC par W D n μ ω o plus H fl j).Y.st.k = j + 1 := by
    intro j
    rw [QPS6eIv.runF_clock par W D ω o _ I1Geom.reg0 H hkf j, hL.start.k]
    omega
  have hF : ∀ j, (RunC par W D n μ ω o plus H fl j).F = I1Geom.fReg W.par H j := by
    intro j
    rw [QPS6eIv.runF_F par W D ω o _ I1Geom.reg0 H hkf j]
    exact (hkF j).2
  have hP := hL.valid
  intro j
  induction j with
  | zero =>
    intro _
    have hR0 : Roster W.P (RunC par W D n μ ω o plus H fl 0).Y := hL.start.roster
    exact ⟨hclk 0, hF 0, hL.start.pcoh, hR0,
      pendZR_roster hfl 0 (roster_wPassC par W _ hP hR0)⟩
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    set x := RunC par W D n μ ω o plus H fl j with hx
    have hd' : (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (RunC par W D n μ ω o plus H fl (j + 1)).F.cells =
          (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells :=
        congrArg (fun w : WSt L => w.F.cells)
          (QPS6eIv.runF_succ par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl j)
      rw [← e, hF (j + 1)]
      exact hL.cells (j + 1) (by omega)
    have hC : I1TStep.ClockH x.F (birthsAt H j) := by
      rw [ihj.F]; exact hL.clock j (by omega)
    have hPO0 : I1TAdm.PartOK (FC.wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := ihj.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := ihj.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hPO : I1TAdm.PartOK (ZS par W D n μ ω o plus H fl j).st x.F := pendZR_partOK hfl j hPO0
    have hco := I1TAdm.coarsen_of (Z := ZS par W D n μ ω o plus H fl j) (c := cfg W.par x.Y.st.k)
      (bs := birthsAt H j) hPO hd'
    have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
    have hCS : ∀ τ : TIx L (birthsAt H j), clip L (tC τ) ⊆ clip L (I1VCompose.tS τ) := by
      intro τ
      obtain ⟨β, hβ, -, he⟩ := rec_of_tix (H := H) τ
      have h1 := (hL.a0 β hβ).1
      have h2 := (hL.a0 β hβ).2
      show clip L ((birthsAt H j).get τ.1).1 ⊆ clip L ((birthsAt H j).get τ.1).2.2
      rw [he]
      exact clip_mono (PP.A2.sub_trans h1 h2)
    have hR1 := roster_opStep W.P hP D (cfg W.par x.Y.st.k) (ZS par W D n μ ω o plus H fl j) x.F (birthsAt H j)
      ihj.rosterZ hco hcell hCS
    have hpc := pcoh_opStep W.P D (cfg W.par x.Y.st.k) (ZS par W D n μ ω o plus H fl j) x.F (birthsAt H j) hd'
    have eY : (RunC par W D n μ ω o plus H fl (j + 1)).Y =
        (opStep W.P D (cfg W.par x.Y.st.k) (ZS par W D n μ ω o plus H fl j) x.F (birthsAt H j)).1 :=
      congrArg (fun w : WSt L => w.Y)
        (QPS6eIv.runF_succ par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl j)
    have eF : (RunC par W D n μ ω o plus H fl (j + 1)).F =
        (opStep W.P D (cfg W.par x.Y.st.k) (ZS par W D n μ ω o plus H fl j) x.F (birthsAt H j)).2 :=
      congrArg (fun w : WSt L => w.F)
        (QPS6eIv.runF_succ par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl j)
    have hRY : Roster W.P (RunC par W D n μ ω o plus H fl (j + 1)).Y := by rw [eY]; exact hR1
    refine ⟨hclk (j + 1), hF (j + 1), ?_, hRY,
      pendZR_roster hfl (j + 1) (roster_wPassC par W _ hP hRY)⟩
    rw [eY, eF]
    exact hpc

/-- **G4 on the filtered run at a legal history**: the base of a pending record of the filtered pass state
assigned to a birth lies in the birth's `B`. -/
theorem g4F (hfl : PendZR fl) {N : ℕ} (hL : RunLegal W n μ ω o plus H N) {j : ℕ} (hj : j ≤ N) :
    ∀ (τ : TIx L (birthsAt H j)) (q : (ZS par W D n μ ω o plus H fl j).st.pend.idx),
      AsgPend W.P (ZS par W D n μ ω o plus H fl j) (tC τ) q →
        (ZS par W D n μ ω o plus H fl j).st.part.phys
            ((ZS par W D n μ ω o plus H fl j).st.pend.entry q).base ⊆ clip L (tB τ) := by
  intro τ q hq
  have hM := runMF (par := par) (D := D) hfl hL j hj
  obtain ⟨hgr, -, hIC⟩ := hq
  have hPC : PCoh (ZS par W D n μ ω o plus H fl j).st (RunC par W D n μ ω o plus H fl j).F := by
    have h0 : PCoh (FC.wPassC par W (RunC par W D n μ ω o plus H fl j)).st (RunC par W D n μ ω o plus H fl j).F :=
      ⟨hM.pcoh.stored, hM.pcoh.free⟩
    exact pendZR_pcoh hfl j h0
  have hd : (RunC par W D n μ ω o plus H fl j).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hM.F]; exact hL.cells j (by omega)
  have hcol : (PP.preimage (RunC par W D n μ ω o plus H fl j).F.cells (tC τ) (W.par.cfg j).collar).Sub (tB τ) := by
    rw [hM.F]; exact hL.collar j hj τ
  refine g4_of hPC hd hM.rosterZ (tC τ) (tB τ) _ hcol q hIC ?_
  have hreach := hM.rosterZ.p3.reach q
  have hs3 : W.P.s = 3 := hL.sched.s
  have hZk : (ZS par W D n μ ω o plus H fl j).st.k = j + 1 := by
    rw [pendZR_clock hfl]; exact hM.k
  have hb : W.P.b (ZS par W D n μ ω o plus H fl j).st.k = W.par.a (j + 2) := by
    rw [hZk]; exact hL.sched.a (j + 2)
  rw [hb] at hgr
  rw [hs3] at hreach
  have hcol3 : 3 * W.par.a (j + 2) ≤ (W.par.cfg j).collar := by
    show 3 * W.par.a (j + 2) ≤ ⌈W.par.K0 * (W.par.a (j + 1) : ℝ)⌉₊
    have hK0 := W.par.K0_ge
    have hr := W.par.hi_ratio (j + 1)
    have ha : (0 : ℝ) ≤ W.par.a (j + 1) := Nat.cast_nonneg _
    have hsc : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
    rw [hsc] at hK0
    have h1 : ((3 * W.par.a (j + 2) : ℕ) : ℝ) ≤ W.par.K0 * (W.par.a (j + 1) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hK0 ha]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

end G4F

/-! ## Legality and the KeepOff statement -/

section Red
open I1OpRun

theorem RunLegal.mono {W : WPar} {n : Numerics} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ} {plus : Config L}
    {H : I1Hist.Hist} {N N' : ℕ} (h : RunLegal W n μ ω o plus H N) (hN : N' ≤ N) :
    RunLegal W n μ ω o plus H N' :=
  ⟨h.valid, h.sched, h.start, h.sorted, h.a0, fun j hj => h.cells j (by omega),
    fun j hj => h.clock j (by omega), fun j hj => h.collar j (by omega)⟩

theorem RunLegal.bs {W : WPar} {n : Numerics} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ} {plus : Config L}
    {H : I1Hist.Hist} {N : ℕ} (h : RunLegal W n μ ω o plus H N) :
    ∀ k', ∀ b ∈ birthsAt H k', b.2.1.Sub b.2.2 := by
  intro k' b hb
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hb
  exact (h.a0 β hβ).2

/-- **KeepOff (the one open invariant left; a parity invariant of the run, no legality).** At a site free at
every clock `≤ k`, a pending record of the filtered pass state of clock `k` whose base misses the site keeps it. -/
def KeepOffStmt : Prop :=
  ∀ (L : ℕ) (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L) (k : ℕ) (x : Fin L),
    PendZR fl → RunLegal W n μ ω o plus H k →
    (∀ k' ≤ k, FreeAt (RunC par W D n μ ω o plus H fl k').Y x ∧
      FreeAt (FC.wPassC par W (RunC par W D n μ ω o plus H fl k')) x) →
    ∀ q : (QPS6eIv.zS par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl k).st.pend.idx,
      x ∉ (QPS6eIv.zS par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl k).st.part.phys
        ((QPS6eIv.zS par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl k).st.pend.entry q).base →
      ParAt x false ((QPS6eIv.zS par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl k).st.pend.entry q).op

/-- A site free in the state of clock `j + 1` lies in no `B` of the births of clock `j`. -/
theorem free_notB {par : I1FRun.Params} {W : WPar} {D : Diag L} {n : Numerics} {μ : ℤ → Bool} {ω : Disorder}
    {o : ℤ} {plus : Config L} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L} {j : ℕ} {x : Fin L}
    (hH : ∀ k', ∀ b ∈ birthsAt H k', b.2.1.Sub b.2.2)
    (hfr : FreeAt (RunC par W D n μ ω o plus H fl (j + 1)).Y x) :
    ∀ τ : TIx L (birthsAt H j), x ∉ clip L (tB τ) := by
  intro τ hx
  obtain ⟨d, hd, hsub⟩ := births_cov (cfg W.par (RunC par W D n μ ω o plus H fl j).Y.st.k)
    (birthsAt H j) (hH j) (RunC par W D n μ ω o plus H fl j).F _ (List.get_mem _ τ.1)
  have hflag := runC_flag_succ par W D n μ ω o plus H fl j
  have hd' : d ∈ (RunC par W D n μ ω o plus H fl (j + 1)).F.cells := by
    rw [runC_F_succ]; exact hd
  have : (RunC par W D n μ ω o plus H fl (j + 1)).Y.st.isPart
      ((RunC par W D n μ ω o plus H fl (j + 1)).Y.st.part.cellOf x) = true := by
    rw [hflag]
    unfold flagOf
    simp only [decide_eq_true_eq]
    exact ⟨d, hd', x, Finset.mem_inter.2 ⟨(RunC par W D n μ ω o plus H fl (j + 1)).Y.st.part.mem_cellOf x,
      clip_mono hsub hx⟩⟩
  have hfr' : (RunC par W D n μ ω o plus H fl (j + 1)).Y.st.isPart
      ((RunC par W D n μ ω o plus H fl (j + 1)).Y.st.part.cellOf x) = false := hfr
  rw [hfr'] at this
  exact absurd this (by simp)

end Red

end QRJobL
