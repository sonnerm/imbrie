import imbrie.QPExtReg
import imbrie.RSAdm
import imbrie.I1ZInvA

/-! # QFTyISpanGen · `H2Rest4` along a completed run (generic), and the atom span of the local run

Type I input, task W3-span (log `imbrie/QF_TYI_Span_log.md`). New file; nothing existing is edited.

`QUGCeJ4.H2Rest4` (the clauses of (H2) that `GF.Roster` does not carry: bookings of the non-positive
atoms, those atoms on at most two cells, kinds inside the booking) was a hypothesis of every consumer
(`QUGCeJ4.ZoneIn4`, `QRS5S.PairIn.span0`): it was never proved for any run. Here it is an INVARIANT of
every completed run `FC.wRunC`, with the same register facts as `QUGCeRoster.runM_of_reg`:

* `H2Inv X` = the three clauses of `H2Rest4` at a state;
* `h2Inv_fstartY` (start, `0 < L`): bare atoms `meeting (bareSites b)` (`PX.RS.rsA_bare_book`), positive
  atoms of the start roster: kind `insert (rlo ..) (buf visit)` inside the booking `buf visit`
  (`I1ZInvA.rlo_mem`);
* `h2Inv_cpassC` (pass): old atoms unchanged on the same partition, a promoted atom has kind
  `.pos g anchor w (phys book)` and the anchor of an ordinary record lies in its booking (`ordAnc`);
* `h2Inv_opStep` (strong step): unassigned atoms are rebooked (`rebook_isBooking`, `card_rebook_le`,
  `phys_subset_rebook`), a new table has booking `{tCell}` and core `clip B ⊆ clip S = cell (tCell)`;
* `h2Inv_wRunC`: the invariant at every clock `≤ N` (copy of the induction of `runM_of_reg`);
* `atomSpan_runLD_of_reg`: `AtomSpan (partF ..) (runLD ..).Y (3 * a_{j+1})` at every `j ≤ jOf`, from
  `H2Inv`, GF's roster (`posBk`, `posJ3`), (J4) (`QUGCeJ4.posJ4_wRunC`) and the coarsening
  (`QUGCeRoster.refines_final`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS QPRun

namespace QFTyISpanGen

open I1OpStep I1OpRun I1WRun PX.FC PX.GF
open QUGCeZone QUGCeSpan I1RLDefs

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- **The clauses of `QUGCeJ4.H2Rest4` at a state.** -/
structure H2Inv (X : State L) : Prop where
  bk : ∀ a, ¬ (X.atom a).IsPos → X.part.IsBooking (X.atom a).book
  small : ∀ a, ¬ (X.atom a).IsPos → (X.atom a).book.card ≤ 2
  kind : ∀ a, kindSupp (X.atom a).kind ⊆ X.part.phys (X.atom a).book

/-- The sites of a bare atom form an interval (copy of `QRBookIv.bareSites_interval`, which lives in a
file outside the compiled cone). -/
theorem bareSites_interval (b : Fin L ⊕ Fin (L + 1)) : PKOutputs.IsInterval (bareSites b) := by
  intro x y z hx hy hxz hzy
  cases b with
  | inl i =>
    simp only [bareSites, Finset.mem_singleton] at hx hy ⊢
    subst hx; subst hy; exact le_antisymm hzy hxz
  | inr k =>
    simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    have := Fin.le_def.1 hxz; have := Fin.le_def.1 hzy
    omega

/-- A singleton is a booking. -/
theorem isBooking_singleton (Q : Partition L) (c : Fin Q.n) : Q.IsBooking {c} := by
  refine ⟨Finset.singleton_nonempty c, ?_⟩
  intro a b i ha hb hai hib
  rw [Finset.mem_singleton] at ha hb ⊢
  subst ha
  subst hb
  exact le_antisymm hib hai

/-- In the partition into singletons, a set of sites lies in the physical interval of its booking. -/
theorem subset_phys_single (S : Finset (Fin L)) : S ⊆ (Partition.single L).phys S := by
  intro i hi
  have hc : i ∈ (Partition.single L).cell ⟨i.val, i.isLt⟩ := by
    rw [Partition.mem_cell]
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  exact (Partition.single L).cell_subset_phys (c := ⟨i.val, i.isLt⟩) hi hc

/-! ## 2. The start -/

section Start
variable (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L)

/-- **`H2Inv` at the canonical start** (any mask, any parameters; `0 < L`). -/
theorem h2Inv_fstartY (hL : 0 < L) : H2Inv (FC.fstartY P n μ ω o L plus).st where
  bk := by
    intro a ha
    rcases a with b | i
    · exact (Partition.single L).meeting_isBooking (PX.NormDrel.bareSites_nonempty hL b)
        (bareSites_interval b)
    · exfalso
      exact ha ⟨_, _, _, _, rfl⟩
  small := by
    intro a ha
    rcases a with b | i
    · exact (PX.RS.rsA_bare_book (FC.fstartY P n μ ω o L plus).st b
        ((Partition.single L).meeting_isBooking (PX.NormDrel.bareSites_nonempty hL b)
          (bareSites_interval b)).1).1
    · exfalso
      exact ha ⟨_, _, _, _, rfl⟩
  kind := by
    intro a
    rcases a with b | i
    · exact (Partition.single L).subset_phys_meeting _
    · have key : ∀ (x : Fin L) (I : Finset (Fin L)), x ∈ I → insert x I ⊆ (Partition.single L).phys I :=
        fun x I hx => Finset.insert_subset_iff.2 ⟨subset_phys_single I hx, subset_phys_single I⟩
      exact key _ _ (I1ZInvA.rlo_mem L i.1.2)

end Start

/-! ## 3. The pass -/

/-- **`H2Inv` through the completed pass** (any primitives, any refusal), given `ordAnc` at the state. -/
theorem h2Inv_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : H2Inv Y.st)
    (hAnc : ∀ i, (Y.st.ord.entry i).anchor ∈ Y.st.part.phys (Y.st.ord.entry i).book) :
    H2Inv (FC.cpassC P Y π lng).st where
  bk := by
    intro a ha
    rcases a with j | i
    · exact h.bk j ha
    · exfalso
      exact ha ⟨_, _, _, _, rfl⟩
  small := by
    intro a ha
    rcases a with j | i
    · exact h.small j ha
    · exfalso
      exact ha ⟨_, _, _, _, rfl⟩
  kind := by
    intro a
    rcases a with j | i
    · exact h.kind j
    · show insert (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Y.st.ord.entry i.1).book) ⊆
        Y.st.part.phys (Y.st.ord.entry i.1).book
      exact Finset.insert_subset_iff.2 ⟨hAnc i.1, subset_rfl⟩

/-! ## 4. The strong step -/

/-- **`H2Inv` through the strong step** of a list of births: the old partition refines the new one, and the
core `clip B` of every new table lies in its cell. -/
theorem h2Inv_opStep (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : H2Inv Z.st)
    (hco : Z.st.part.Refines (sPart L (cc (commitBs c F bs))))
    (htab : ∀ τ : TIx L bs, clip L (tB τ) ⊆
      (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ)) :
    H2Inv (opStep P D c Z F bs).1.st where
  bk := by
    intro a ha
    rcases a with j | τ
    · have ha' : ¬ (Z.st.atom j.1).IsPos := fun hp => by
        obtain ⟨p, x, α, I0, hk⟩ := hp
        exact ha ⟨p, x, α, I0, hk⟩
      exact Z.st.part.rebook_isBooking (h.bk j.1 ha')
    · exact isBooking_singleton _ _
  small := by
    intro a ha
    rcases a with j | τ
    · have ha' : ¬ (Z.st.atom j.1).IsPos := fun hp => by
        obtain ⟨p, x, α, I0, hk⟩ := hp
        exact ha ⟨p, x, α, I0, hk⟩
      exact (Z.st.part.card_rebook_le hco _).trans (h.small j.1 ha')
    · show ({sCell (cc (commitBs c F bs)) bs τ} : Finset _).card ≤ 2
      simp
  kind := by
    intro a
    rcases a with j | τ
    · exact (h.kind j.1).trans (Z.st.part.phys_subset_rebook _ _)
    · show clip L (tB τ) ⊆ (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ}
      rw [Partition.phys_singleton]
      exact htab τ

/-! ## 5. The run -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **`H2Inv` at every clock `≤ N` of a completed run** (any rule, sample, start, history), under the
hypotheses of `QUGCeRoster.runM_of_reg` and `H2Inv` of the start. -/
theorem h2Inv_wRunC (hP : W.P.Valid) (hs : StartM W.P Y0 F0)
    (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA0 : ∀ β ∈ H, β.C.Sub β.B ∧ β.B.Sub β.S)
    (N : ℕ) (hfd : ∀ j ≤ N, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < N, I1TStep.ClockH (I1Geom.fReg W.par H j) (birthsAt H j))
    (h0 : H2Inv Y0.st) :
    ∀ j ≤ N, H2Inv (wRunC par W D ω o Y0 F0 H j).Y.st := by
  have hM := QUGCeRoster.runM_of_reg (par := par) (D := D) (ω := ω) (o := o) hP hs hsort hA0 N hfd hck
  intro j
  induction j with
  | zero =>
    intro _
    exact h0
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hMj := hM j (by omega)
    set x := wRunC par W D ω o Y0 F0 H j with hx
    have hd' : (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
          (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells := rfl
      rw [← e, (hM (j + 1) hj).F]
      exact hfd (j + 1) hj
    have hC : I1TStep.ClockH x.F (birthsAt H j) := by
      rw [hMj.F]
      exact hck j (by omega)
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := hMj.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := hMj.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := birthsAt H j) hPO hd'
    have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
    have htab : ∀ τ : TIx L (birthsAt H j), clip L (tB τ) ⊆
        (sPart L (cc (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)))).cell
          (sCell (cc (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j))) (birthsAt H j) τ) := by
      intro τ
      rw [hcell τ]
      obtain ⟨β, hβ, -, he⟩ := rec_of_tix (H := H) τ
      have h2 := (hA0 β hβ).2
      show clip L ((birthsAt H j).get τ.1).2.1 ⊆ clip L ((birthsAt H j).get τ.1).2.2
      rw [he]
      exact clip_mono h2
    have hpass : H2Inv (wPassC par W x).st :=
      h2Inv_cpassC W.P x.Y _ _ ihj hMj.roster.st.ordAnc
    exact h2Inv_opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (birthsAt H j) hpass hco htab

end Run

/-! ## 6. The atom span of the local run of a row -/

section Local
open QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeRun
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {y : coords e → ℝ}

/-- **The coarsening along the local run** (`QRS5R.refines_rowReg`, with the register facts as
hypotheses): the partition of every state up to the row's clock refines the final one. -/
theorem refines_of_reg (hvalid : (F.Pr γ (ofBox e y)).Valid)
    (hstart : StartM (F.Pr γ (ofBox e y)) (startL F par' γ L e r y) I1Geom.reg0)
    (hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S)
    (hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)) :
    ∀ k ≤ jOf F.par e,
      (runLD F par' γ L e r (F.D L) y k).Y.st.part.Refines (partF F par' γ L e r y) := by
  intro k hk
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
  have hF : (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [runLD_eq, (hM (jOf F.par e) le_rfl).F]
    exact hfd _ le_rfl
  have hpc : ∀ j ≤ jOf F.par e,
      PCoh (runLD F par' γ L e r (F.D L) y j).Y.st (runLD F par' γ L e r (F.D L) y j).F := fun j hj => by
    rw [runLD_eq]; exact (hM j hj).pcoh
  exact QUGCeRoster.refines_final (hpc k hk) (hpc _ le_rfl) hF (by
    rw [runLD_eq, runLD_eq]
    exact QUGCeRoster.cells_sub_later k (jOf F.par e) hk)

/-- **`AtomSpan` of the rule's local run, from the register facts** (generic: any rule family, any sample
`y`): `H2Inv` of the start, (J4) of the start, `s ≤ 3`, `1 ≤ a_k`, a nondecreasing schedule. -/
theorem atomSpan_runLD_of_reg (hs3 : (F.Pr γ (ofBox e y)).s ≤ 3)
    (ha1 : ∀ k, 1 ≤ (F.Pr γ (ofBox e y)).a k)
    (hmono : ∀ k, (F.Pr γ (ofBox e y)).a k ≤ (F.Pr γ (ofBox e y)).a (k + 1))
    (hL0 : 0 < L) (hvalid : (F.Pr γ (ofBox e y)).Valid)
    (hstart : StartM (F.Pr γ (ofBox e y)) (startL F par' γ L e r y) I1Geom.reg0)
    (hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S)
    (hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j))
    (h40 : QUGCeJ4.PosLt (startL F par' γ L e r y)
      ((F.Pr γ (ofBox e y)).a (startL F par' γ L e r y).st.k)) :
    ∀ j ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y j).Y
        (3 * aR F γ e y (j + 1)) := by
  intro j hj
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
  have hMj := hM j hj
  have hInv : H2Inv (runLD F par' γ L e r (F.D L) y j).Y.st :=
    h2Inv_wRunC (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L) (ω := ofBox e y) (o := 0)
      hvalid hstart (decH_sorted r.1) hA (jOf F.par e) hfd hck
      (h2Inv_fstartY _ _ _ _ _ _ hL0) j hj
  have hJ4 := QUGCeJ4.posJ4_wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) hmono h40 j
  have h2 : H2At (F.Pr γ (ofBox e y)) (runLD F par' γ L e r (F.D L) y j).Y := by
    refine ⟨fun a => ?_, hMj.roster.st.posJ3, hJ4, hInv.small, hInv.kind⟩
    by_cases hp : ((runLD F par' γ L e r (F.D L) y j).Y.st.atom a).IsPos
    · obtain ⟨p, x, α, I0, hk⟩ := hp
      exact hMj.roster.st.posBk a p x α I0 hk
    · exact hInv.bk a hp
  have hk : (runLD F par' γ L e r (F.D L) y j).Y.st.k = j + 1 := hMj.k
  have hj2 := atomJ_of_H2 h2 hs3 (ha1 _)
  rw [hk] at hj2
  exact atomSpan_of (refines_of_reg hvalid hstart hA hfd hck j hj) hj2

end Local

end QFTyISpanGen
