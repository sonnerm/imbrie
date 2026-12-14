import imbrie.QUGCfRun
import imbrie.QULeBB
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.I1RLStepIso

/-! # QRS5PReg · the roster invariant (GF's `RunM`) along a PROVIDER run

Round of 2026-12-09, item S5P, prefix `QRS5P`. Log: `imbrie/QR_S5P_log.md`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5P

open PX.GF I1WRun I1OpStep I1OpRun PX.FC QUO2aRun QUGCfStep I1RLStepIso

variable {L : ℕ}

/-- The roster invariant does not see operator values. -/
theorem roster_reval {P : PX.Params} {Y : GState L} (h : Roster P Y) (fa : Y.st.aIdx → Op L)
    (fo : Y.st.ord.idx → Op L) (fp : Y.st.pend.idx → Op L)
    (fg : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) : Roster P (reval Y fa fo fp fg) :=
  ⟨⟨h.st.ordAnc, h.st.ordBk, h.st.ordJ3, h.st.ordPos, h.st.posBk, h.st.posJ3, h.st.pendBk,
    h.st.pendGF⟩, ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩, ⟨h.p3.npos, h.p3.grade, h.p3.reach⟩⟩

theorem roster_stripW {P : PX.Params} {Y : GState L} (h : Roster P Y) : Roster P (FH.stripW Y) :=
  ⟨h.st, ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩, ⟨h.p3.npos, h.p3.grade, h.p3.reach⟩⟩

theorem roster_of_stripW {P : PX.Params} {Y : GState L} (h : Roster P (FH.stripW Y)) : Roster P Y :=
  ⟨h.st, ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩, ⟨h.p3.npos, h.p3.grade, h.p3.reach⟩⟩

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
  (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ) (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool)

/-- **The roster invariant of a provider step's output** (any rotations, any table modes): names do not
see the rotations (`stepDataT` has the names of `stepData`; the table modes change only operators). -/
theorem roster_outT (D : Diag L) (hP : P.Valid) (h : Roster P Z) (hco : I1VCompose.Coarsen Z R')
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ)) :
    Roster P (outR (stepDataT P Z R' bs (fun i => rot (bs.get i))) (fun τ => cm (bs.get τ.1))) := by
  have h0 := roster_stepData P D Z R' bs hP h hco hcell hCS
  have h1 : Roster P (Out P D Z bs (FH.Reg.cc R') R') := roster_stripW h0
  have h2 := roster_reval h1
  refine roster_of_stripW ?_
  have e := outT_eq P D Z R' bs rot cm
  show Roster P (OutT P Z R' bs rot cm)
  rw [e]
  exact h2 _ _ _ _

/-- **The partition after a provider step is coherent with the register after it** (names only). -/
theorem pcoh_outT (hd : R'.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (cn : (stepDataT P Z R' bs (fun i => rot (bs.get i))).tIdx → Bool) :
    PCoh (outR (stepDataT P Z R' bs (fun i => rot (bs.get i))) cn).st R' := by
  constructor
  · intro c0 hc
    rcases partOf_cases L _ hd c0 with h | h
    · exact h.2
    · exact absurd (h.1 ▸ hc : false = true) (by simp)
  · intro c0 hc
    rcases partOf_cases L _ hd c0 with h | h
    · exact absurd (h.1 ▸ hc : true = false) (by simp)
    · exact h.2

end Step

section Step2
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
  (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)

/-- **Graded finiteness of a provider step's output** (any rotations, any table modes). -/
theorem gf_outT (h : Roster P Z) (hG : Z.st.GradedFinite)
    (cn : (stepDataT P Z R' bs (fun i => rot (bs.get i))).tIdx → Bool) :
    (outR (stepDataT P Z R' bs (fun i => rot (bs.get i))) cn).st.GradedFinite := by
  intro p
  have h1 : Set.Finite (Sum.inl '' {i | (Z.st.ord.entry i).grade = p} :
      Set (outR (stepDataT P Z R' bs (fun i => rot (bs.get i))) cn).st.ord.idx) := (hG p).image _
  have h2 : Set.Finite {q : (stepDataT P Z R' bs (fun i => rot (bs.get i))).Rel |
      (Z.st.pend.entry q.1).grade = p} :=
    ((h.st.pendGF p).preimage Subtype.val_injective.injOn)
  refine (h1.union (h2.image Sum.inr)).subset ?_
  intro i hi
  rcases i with i | q
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨q, hi, rfl⟩

end Step2

/-! ## The metadata invariant along a provider run -/

section Run
variable (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The metadata invariant of clock `j` of a provider run** (GF's `RunM` for `wRunR`). -/
structure RunMR (j : ℕ) : Prop where
  k : (wRunR par W R cn ω o Y0 F0 H j).Y.st.k = j + 1
  F : (wRunR par W R cn ω o Y0 F0 H j).F = I1Geom.fReg W.par H j
  pcoh : PCoh (wRunR par W R cn ω o Y0 F0 H j).Y.st (wRunR par W R cn ω o Y0 F0 H j).F
  roster : Roster W.P (wRunR par W R cn ω o Y0 F0 H j).Y
  rosterZ : Roster W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))

variable {par W R cn ω o Y0 F0 H}

/-- **GF's `RunM` along ANY provider run** (any rotations, any table modes), from per-clock register facts
(as `QUGCeRoster.runM_of_reg`): the pass is the same function, the step is `roster_outT`/`pcoh_outT`, the
register and the clock are the completed run's (`QUGCfRun.wRunR_FK`). -/
theorem runMR_of_reg (D : Diag L) (hP : W.P.Valid) (hs : StartM W.P Y0 F0)
    (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA0 : ∀ β ∈ H, β.C.Sub β.B ∧ β.B.Sub β.S)
    (N : ℕ) (hfd : ∀ j ≤ N, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < N, I1TStep.ClockH (I1Geom.fReg W.par H j) (birthsAt H j)) :
    ∀ j ≤ N, RunMR par W R cn ω o Y0 F0 H j := by
  have hkF := fun j => kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
    (H := H) hs.k hs.reg hsort j
  have hFK := fun j => QUGCfRun.wRunR_FK par W ω o Y0 F0 H R cn D j
  intro j
  induction j with
  | zero =>
    intro _
    have hR0 : Roster W.P (wRunR par W R cn ω o Y0 F0 H 0).Y :=
      ⟨hs.roster.st, ⟨hs.roster.p2.ival, hs.roster.p2.sub, hs.roster.p2.anchor⟩,
        ⟨hs.roster.p3.npos, hs.roster.p3.grade, hs.roster.p3.reach⟩⟩
    exact ⟨((hFK 0).2.trans (hkF 0).1), ((hFK 0).1.trans (hkF 0).2), hs.pcoh, hR0,
      roster_wPassC par W _ hP hR0⟩
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    set x := wRunR par W R cn ω o Y0 F0 H j with hx
    have hFj1 : (wRunR par W R cn ω o Y0 F0 H (j + 1)).F = I1Geom.fReg W.par H (j + 1) :=
      (hFK (j + 1)).1.trans (hkF (j + 1)).2
    have hd' : (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (wRunR par W R cn ω o Y0 F0 H (j + 1)).F.cells =
          (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells := rfl
      rw [← e, hFj1]
      exact hfd (j + 1) hj
    have hC : I1TStep.ClockH x.F (birthsAt H j) := by
      rw [ihj.F]; exact hck j (by omega)
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := ihj.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := ihj.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := birthsAt H j) hPO hd'
    have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
    have hCS : ∀ τ : TIx L (birthsAt H j), clip L (tC τ) ⊆ clip L (I1VCompose.tS τ) := by
      intro τ
      obtain ⟨β, hβ, -, he⟩ := rec_of_tix (H := H) τ
      have h1 := (hA0 β hβ).1
      have h2 := (hA0 β hβ).2
      show clip L ((birthsAt H j).get τ.1).1 ⊆ clip L ((birthsAt H j).get τ.1).2.2
      rw [he]
      exact clip_mono (PP.A2.sub_trans h1 h2)
    have hR1 : Roster W.P (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y :=
      roster_outT W.P (wPassC par W x) (cc (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)))
        (birthsAt H j) (fun c => R j c (wPassC par W x)) (fun c => cn j c) D hP ihj.rosterZ hco hcell hCS
    have hpc : PCoh (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y.st
        (wRunR par W R cn ω o Y0 F0 H (j + 1)).F :=
      pcoh_outT W.P (wPassC par W x) (cc (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)))
        (birthsAt H j) (fun c => R j c (wPassC par W x)) hd' _
    exact ⟨((hFK (j + 1)).2.trans (hkF (j + 1)).1), hFj1, hpc, hR1, roster_wPassC par W _ hP hR1⟩

/-- **Graded finiteness along a provider run** (before and after the pass), from `RunMR` and the start. -/
theorem gf_runR (hP : W.P.Valid) (N : ℕ) (hR : ∀ j < N, RunMR par W R cn ω o Y0 F0 H j)
    (h0 : Y0.st.GradedFinite) :
    ∀ j ≤ N, (wRunR par W R cn ω o Y0 F0 H j).Y.st.GradedFinite := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact gf_outT W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)) _ _
      (fun c => R j c (wPassC par W (wRunR par W R cn ω o Y0 F0 H j)))
      (hR j (by omega)).rosterZ (o1a_cpassC W.P hP _ _ _ (ih (by omega))) _

/-- **`PendBB` along ANY provider run** (pending bookings inside their bases), from the start: the pass
keeps it, the provider step rebooks book and base onto the new partition (it does not touch the pending
records' names). -/
theorem pendBB_runR (h0 : QULe.PendBB Y0.st) :
    ∀ j, QULe.PendBB (wRunR par W R cn ω o Y0 F0 H j).Y.st
  | 0 => h0
  | j + 1 => fun q =>
    QULe.pendBB_out (stepDataT W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))
      (cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H j).Y.st.k)
        (wRunR par W R cn ω o Y0 F0 H j).F (birthsAt H j)))
      (birthsAt H j) (fun i => R j ((birthsAt H j).get i)
        (wPassC par W (wRunR par W R cn ω o Y0 F0 H j))))
      (QULe.pendBB_cpassC W.P _ _ _ (pendBB_runR h0 j)) q

/-- **`Book`** of a provider run state, from its roster. -/
theorem book_of_roster {Y : GState L} {P : PX.Params} (h : Roster P Y) : I1RPShell.Book Y :=
  ⟨h.st.ordBk, h.st.ordAnc, fun j hj => by
    obtain ⟨p, x, α, I0, hk⟩ := hj
    exact h.st.posBk j p x α I0 hk⟩

end Run

end QRS5P
