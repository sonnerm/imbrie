import imbrie.QRLEFactsZone
import imbrie.QUZpLk
import imbrie.QUZpSplit
import imbrie.I1MSupp
import imbrie.I1WPrim
import imbrie.I1FTens

/-! # QRLEFactsZoneAsmGen · the pass in zone form with the bare-buffer clause for SELECTED records only

`QUZp.PassG`/`PassZ` ask the bare-buffer clause `lk` for every record, but the completed pass reads shells
of selected records only (`short ⊆ sel`), and the run metadata (`HLFZoneMetaStmt`) bounds the diameter of
selected records only. `PassS` is `QUZp.PassG` with `lk` for `i ∈ Weak.sel`; the lemmas of `QUZpGen` are
redone with the extra membership (copied text, the one change being `hi : i ∈ Weak.sel`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QRLE
open QUZp

open MBL ImbrieModel PX I1FTens I1WPrim I1MSupp

variable {L : ℕ}

/-- **The hypotheses of a pass in zone form, for arbitrary primitives `π`**: `QUZp.PassZ` with the frame
clauses replaced by the two support facts of the primitives that the pass reads. -/
structure PassS (P : PX.Params) (X : State L) (π : I1WPass.Prim X) (Z Z' : Finset (Fin L))
    (Oh : Finset (Fin X.part.n)) : Prop where
  zinv : QUSv.ZInv Z X
  ordBk : ∀ i, X.part.IsBooking (X.ord.entry i).book
  /-- the split of a record acts on the cells `hatC` of its booking -/
  gd : ∀ i, MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book)) (π.gd i)
  /-- the shell of an admissible index acts on the cells `hatC` of its booking -/
  A : ∀ i t, t ∈ Weak.shells X i →
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) (π.A i t)
  bare : ∀ j src, (X.atom j).kind = .bare src → MFI.SupportedOn (bareSites src) (X.atom j).op
  tabOne : ∀ j, (X.atom j).IsTable → ∃ c, (X.atom j).book = {c}
  hZ : Z' ⊆ Z
  hO : outCells Z X ⊆ Oh
  leave : ∀ j, ¬ X.part.phys (X.atom j).book ⊆ Z → (X.atom j).book ⊆ Oh
  dis : Disjoint Z' (X.part.phys Oh)
  lk : ∀ j src, (X.atom j).kind = .bare src → ∀ i ∈ Weak.sel P X, ∀ t ∈ Weak.shells X i,
    Commute (X.atom j).op (π.A i t) ∨
      bareSites src ⊆ X.part.phys (hatC Z' X Oh (Weak.base X i))

section Gen
variable {P : PX.Params} {X : State L} {π : I1WPass.Prim X} {Z Z' : Finset (Fin L)}
  {Oh : Finset (Fin X.part.n)} (lng : X.ord.idx → Prop)

theorem Ahat_hatS (h : PassS P X π Z Z' Oh) (x : FC.AccIx P X π lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.tBook X x.1.1 x.1.2)))
      (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  WeakB.supp_smul _ ((h.A _ _ (GF.SP2.acc_memC P π lng x).2).mono
    (X.part.phys_mono (hatC_le h.hZ h.hO)))

theorem nest_hatS (h : PassS P X π Z Z' Oh) :
    ∀ (m : ℕ) (w : Fin m → FC.AccIx P X π lng) (K : Finset (Fin X.part.n)) (F₀ : Op L),
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh K)) F₀ →
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh
          (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2)))
        (FC.nest P X π lng F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hF
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact hF
  | succ m ih =>
    intro w K F₀ hF
    have hF' : MFI.SupportedOn (X.part.phys (hatC Z' X Oh (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2)))
        (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀) := by
      refine (WeakB.supp_comm (Ahat_hatS lng h (w 0)) hF).mono ?_
      rw [← X.part.phys_union, Finset.union_comm]
      exact X.part.phys_mono hatC_union
    rw [GF.SP2.union_consC, GF.SP2.nest_consC]
    exact ih (fun i : Fin m => w i.succ) _ _ hF'

theorem commAtom_hatS (h : PassS P X π Z Z' Oh) {i : X.ord.idx} (hi : i ∈ Weak.sel P X) {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (j : X.aIdx) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i)))
      (comm (π.A i t) (X.atom j).op) := by
  have hA := h.A i t ht
  have htb : Weak.tBook X i t ⊆ Weak.base X i := tBook_sub_base (h.ordBk i) ht
  have hAb : X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono htb))
  have key : (((X.atom j).book ∩ Weak.tBook X i t).Nonempty → (X.atom j).book ⊆ Weak.base X i) →
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i)))
        (comm (π.A i t) (X.atom j).op) := by
    intro hin
    by_cases hjZ : X.part.phys (X.atom j).book ⊆ Z
    · have hd := h.zinv.atomIn j hjZ
      by_cases hm : ((X.atom j).book ∩ hatC Z X (outCells Z X) (Weak.tBook X i t)).Nonempty
      · have hm' : ((X.atom j).book ∩ Weak.tBook X i t).Nonempty := by
          obtain ⟨c, hc⟩ := hm
          have hcb := (Finset.mem_inter.1 hc).1
          rcases Finset.mem_union.1 (hatC_sub (Finset.mem_inter.1 hc).2) with h' | h'
          · exact ⟨c, Finset.mem_inter.2 ⟨hcb, h'⟩⟩
          · exact absurd ((X.part.cell_subset_phys hcb).trans hjZ) (Finset.mem_filter.1 h').2
        refine (WeakB.supp_comm hA hd).mono (Finset.union_subset hAb ?_)
        exact X.part.phys_mono ((hin hm').trans self_sub_hatC)
      · have hdis : Disjoint (X.part.phys (X.atom j).book)
            (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) :=
          I1MPass.disj_phys _ (Finset.disjoint_iff_inter_eq_empty.2
            (Finset.not_nonempty_iff_eq_empty.1 hm))
        rw [comm_eq_zero (Loc.commute hd hA hdis)]
        exact IntervalAverage.supportedOn_zero _
    · have hd : MFI.SupportedOn (X.part.phys Oh) (X.atom j).op :=
        (h.zinv.atom j).mono (Finset.union_subset (X.part.phys_mono (h.leave j hjZ))
          ((compl_sub_out Z X).trans (X.part.phys_mono h.hO)))
      by_cases hb : X.part.phys (Weak.base X i) ⊆ Z'
      · have htZ : X.part.phys (Weak.tBook X i t) ⊆ Z' := (X.part.phys_mono htb).trans hb
        rw [hatC_of_in (htZ.trans h.hZ)] at hA
        have hdis : Disjoint (X.part.phys Oh) (X.part.phys (Weak.tBook X i t)) :=
          (Finset.disjoint_of_subset_left htZ h.dis).symm
        rw [comm_eq_zero (Loc.commute hd hA hdis)]
        exact IntervalAverage.supportedOn_zero _
      · refine (WeakB.supp_comm hA hd).mono ?_
        rw [hatC_of_out hb, ← X.part.phys_union]
        refine X.part.phys_mono (Finset.union_subset ?_ subset_union_right)
        exact hatC_sub.trans (union_subset_union htb h.hO)
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨Kc, ρ⟩
  · rcases h.lk j src hk i hi t ht with hc | hs
    · rw [comm_eq_zero hc]
      exact IntervalAverage.supportedOn_zero _
    · exact (WeakB.supp_comm hA (h.bare j src hk)).mono (Finset.union_subset hAb hs)
  · refine key fun hm => ?_
    obtain ⟨c, hc⟩ := hm
    exact pos_sub_layer X ⟨p, x, α, I0, hk⟩
      ⟨c, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hc).1,
        tBook_sub_layer (h.ordBk i) ht (Finset.mem_inter.1 hc).2⟩⟩
  · refine key fun hm => ?_
    obtain ⟨c₀, hc₀⟩ := h.tabOne j ⟨Kc, ρ, hk⟩
    obtain ⟨c, hc⟩ := hm
    rw [hc₀] at hc ⊢
    have e : c = c₀ := Finset.mem_singleton.1 (Finset.mem_inter.1 hc).1
    rw [Finset.singleton_subset_iff, ← e]
    exact htb (Finset.mem_inter.1 hc).2

theorem ord_hatS (h : PassS P X π Z Z' Oh) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      (X.ord.entry i).op :=
  hat_of_tiers (h.zinv.ord i) (h.zinv.ordIn i)

theorem R_hatS (h : PassS P X π Z Z' Oh) (i : X.ord.idx) (hi : i ∈ Weak.sel P X) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i))) (FC.R P X π lng i) := by
  have hbase : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono (book_sub_base' X i)))
  unfold FC.R
  split_ifs with hl
  · exact (ord_hatS h i).mono hbase
  · refine IntervalAverage.SupportedOn.add' (((ord_hatS h i).sub (h.gd i)).mono hbase) ?_
    unfold I1WPass.Aghat I1WPass.Ahat
    rw [comm_sum_left]
    refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
    rw [comm_smul_left]
    refine WeakB.supp_smul _ ?_
    unfold State.D
    rw [comm_sum_right]
    exact IntervalAverage.SupportedOn.sum' _ fun j _ =>
      commAtom_hatS h hi (Finset.mem_filter.1 ht).1 j

theorem seed_hatS (h : PassS P X π Z Z' Oh) (s : FC.Seed P X π lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (FC.sBook P X π lng s))) (FC.sOp P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hle : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (X.ord.entry i).book) :=
    X.part.phys_mono (hatC_le h.hZ h.hO)
  have hbase : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono (book_sub_base' X i)))
  cases κ
  · exact (ord_hatS h i).mono hle
  · exact (h.gd i).mono hle
  · exact ((ord_hatS h i).sub (h.gd i)).mono hle
  · exact R_hatS lng h i (Finset.mem_filter.1 hv.1).1
  · exact (ord_hatS h i).mono hbase

theorem word_hatS (h : PassS P X π Z Z' Oh) (w : FC.Word P X π lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (FC.wBook P X π lng w))) (FC.wOp P X π lng w) :=
  WeakB.supp_smul _ (nest_hatS lng h w.1 w.2.1.2 _ _ (seed_hatS lng h w.2.1.1))

/-- **The pass in zone form for arbitrary primitives.** -/
theorem zinv_wstateS (h : PassS P X π Z Z' Oh) : QUSv.ZInv Z' (FC.wstateZ P X π lng) := by
  have h0 := h.zinv.anti h.hZ
  have hpend : ∀ q, MFI.SupportedOn (X.part.phys (hatC Z' X Oh (X.pend.entry q).base))
      (X.pend.entry q).op := fun q =>
    (hat_of_tiers (h.zinv.pend q) (h.zinv.pendIn q)).mono (X.part.phys_mono (hatC_le h.hZ h.hO))
  have hP : ∀ q : (FC.pendWZ P X π lng).idx,
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh ((FC.pendWZ P X π lng).entry q).base))
        ((FC.pendWZ P X π lng).entry q).op := by
    rintro ((q | i | w | w) | z)
    · exact hpend q
    · exact R_hatS lng h i.1 i.2
    · exact word_hatS lng h w.1
    · exact WeakB.supp_smul _ (nest_hatS lng h w.1 w.2.1.2 _ _ (hpend w.2.1.1))
    · exact WeakB.supp_smul _ (nest_hatS lng h z.1 z.2.1.2 _ _ (R_hatS lng h z.2.1.1.1 z.2.1.1.2.1))
  have hOrd : ∀ i : (FC.ordW' P X π lng).idx,
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh ((FC.ordW' P X π lng).entry i).book))
        ((FC.ordW' P X π lng).entry i).op := by
    rintro (i | w)
    · exact (ord_hatS h i.1).mono (X.part.phys_mono (hatC_le h.hZ h.hO))
    · exact word_hatS lng h w.1
  refine ⟨fun i => (tiers h.dis (hOrd i)).1, fun i => (tiers h.dis (hOrd i)).2,
    fun q => (tiers h.dis (hP q)).1, fun q => (tiers h.dis (hP q)).2, ?_, ?_⟩
  · rintro (j | ⟨i, hi⟩)
    · exact h0.atom j
    · exact (tiers h.dis ((h.gd i).mono (X.part.phys_mono (hatC_le h.hZ h.hO)))).1
  · rintro (j | ⟨i, hi⟩)
    · exact h0.atomIn j
    · exact (tiers h.dis ((h.gd i).mono (X.part.phys_mono (hatC_le h.hZ h.hO)))).2

end Gen


/-- **`PassS` for the rule's/completed shells from the zone inputs**: the bare-buffer clause for selected
records from (J5) inside the zone and the pad. (`QUZp.lk_of` with `i ∈ sel`.) -/
theorem lk_ofS {par : I1FRun.Params} {P : PX.Params} {X : State L} {F : PP.Reg}
    {gt : PP.Iv → ℝ × ℝ} {Z Z' : Finset (Fin L)} {Oh : Finset (Fin X.part.n)}
    (hz : QUSv.ZInv Z X) (hbk : ∀ i, X.part.IsBooking (X.ord.entry i).book)
    (hpos : PosIval X) (hZ : Z' ⊆ Z)
    (hbd : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag ∧
      MFI.SupportedOn (bareSites src) (X.atom j).op ∧ bareSites src ⊆ X.part.phys (X.atom j).book)
    (hj5 : ∀ j src i, (X.atom j).kind = .bare src → X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book →
      Commute (X.atom j).op (X.ord.entry i).op)
    (hpad : ∀ j src i t, (X.atom j).kind = .bare src → i ∈ Weak.sel P X → t ∈ Weak.shells X i →
      ¬ X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ Disjoint (bareSites src) (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) →
      (X.atom j).book ⊆ Weak.base X i ∪ Oh) :
    ∀ j src, (X.atom j).kind = .bare src → ∀ i ∈ Weak.sel P X, ∀ t ∈ Weak.shells X i,
      Commute (X.atom j).op ((I1WTRun.compPrimT par P F gt X).A i t) ∨
        bareSites src ⊆ X.part.phys (hatC Z' X Oh (Weak.base X i)) := by
  intro j src hk i hsel t ht
  obtain ⟨hd, hs, hsb⟩ := hbd j src hk
  by_cases hi : X.part.phys (X.ord.entry i).book ⊆ Z
  · by_cases hin : bareSites src ⊆ X.part.phys (X.ord.entry i).book
    · exact Or.inr (hin.trans (X.part.phys_mono ((book_sub_base' X i).trans self_sub_hatC)))
    · exact Or.inl (commute_shellS P (coreUnits F gt) i t hd (EC_of_comm hd (hj5 j src i hk hi hin)))
  · by_cases hdj : Disjoint (bareSites src)
        (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)))
    · exact Or.inl (Loc.commute hs (A_hat0 hz hbk hpos ht) hdj)
    · right
      have hb : ¬ X.part.phys (Weak.base X i) ⊆ Z' := fun hb =>
        hi (((X.part.phys_mono (book_sub_base' X i)).trans hb).trans hZ)
      rw [hatC_of_out hb]
      exact hsb.trans (X.part.phys_mono (hpad j src i t hk hsel ht hi hdj))

/-- **The completed pass in zone form (selected-record bare buffer).** -/
theorem passS_comp {par : I1FRun.Params} {P : PX.Params} {X : State L} {F : PP.Reg}
    {gt : PP.Iv → ℝ × ℝ} {Z Z' : Finset (Fin L)} {Oh : Finset (Fin X.part.n)}
    (frs : FrS Z X F) (hz : QUSv.ZInv Z X) (hbk : ∀ i, X.part.IsBooking (X.ord.entry i).book)
    (hpos : PosIval X) (htab : ∀ j, (X.atom j).IsTable → ∃ c, (X.atom j).book = {c}) (hZ : Z' ⊆ Z)
    (hO : outCells Z X ⊆ Oh)
    (hleave : ∀ j, ¬ X.part.phys (X.atom j).book ⊆ Z → (X.atom j).book ⊆ Oh)
    (hdis : Disjoint Z' (X.part.phys Oh))
    (hbd : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag ∧
      MFI.SupportedOn (bareSites src) (X.atom j).op ∧ bareSites src ⊆ X.part.phys (X.atom j).book)
    (hj5 : ∀ j src i, (X.atom j).kind = .bare src → X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book →
      Commute (X.atom j).op (X.ord.entry i).op)
    (hpad : ∀ j src i t, (X.atom j).kind = .bare src → i ∈ Weak.sel P X → t ∈ Weak.shells X i →
      ¬ X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ Disjoint (bareSites src) (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) →
      (X.atom j).book ⊆ Weak.base X i ∪ Oh) :
    PassS P X (I1WTRun.compPrimT par P F gt X) Z Z' Oh :=
  ⟨hz, hbk, fun i => splitT_hat par frs _ (ord_hat0 hz i),
    fun _ _ ht => A_hat0 (par := par) (F := F) (gt := gt) hz hbk hpos ht,
    fun j src hk => (hbd j src hk).2.1, htab, hZ, hO, hleave, hdis,
    lk_ofS (par := par) (F := F) (gt := gt) hz hbk hpos hZ hbd hj5 hpad⟩

/-- `ZInv Z'` after the completed pass of a run state. -/
theorem zinv_wPassS (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L}
    {Z Z' : Finset (Fin L)} {Oh : Finset (Fin x.Y.st.part.n)}
    (h : PassS W.P x.Y.st (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st) Z Z' Oh) :
    QUSv.ZInv Z' (PX.FC.wPassC par W x).st :=
  zinv_wstateS (I1JPass.IsLongF W.P x.Y.st) h

end QRLE
