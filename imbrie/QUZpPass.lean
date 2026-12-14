import imbrie.QUZpShell
import imbrie.QUZpSplit
import imbrie.QUSvPad
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1MSupp
import imbrie.QUZfZero

/-! # QUZpPass · the completed pass in zone form: the support invariant `ZInv` through `FC.cpassC`

Round of 2026-12-08 00:25, worker QUZ, block Z2. Plan: `imbrie/QU_PLAN_COLLAR.md` C1–C5. Log:
`imbrie/QU_Z_log.md`.

`QUSv.ZPassC`/`ZPassC1` ("the completed pass maps `ZInv Z` to `ZInv Z'`") were hypotheses. Here the pass is
PROVED in zone form, for the completed primitives `I1WTRun.compPrimT par P F gt X` (split `splitT`, shells
`shellS`) and ANY refusal predicate, from the hypotheses `PassZ` at the state before the pass:

* `frs`: the support-level frame clauses `QUZp.FrS` (zone (F-a), tables); NO frame resolution;
* `zinv`: `QUSv.ZInv Z X`;
* metadata: bookings of records are bookings, positive atoms have interval bookings, a table is booked on
  one cell; bare atoms act on their sites;
* the new zone `Z' ⊆ Z` and a set of cells `Oh` (the cells given up): `Oh` contains every cell not inside
  `Z` and the booking of every atom not inside `Z`, and `Z'` misses the sites of `Oh`;
* `lk` (the ONE operator clause, the bare buffer (J5) in the form the pass reads): a bare atom commutes
  with a shell, or its sites lie in the cells carrying the residual of that shell's principal.

How: every operator of the pass is supported on `phys (hatC … K)`, `K` its nominal cells, where
`hatC Z X O K = K` if `phys K ⊆ Z` and `K ∪ O` otherwise. This one statement carries both tiers of `ZInv`,
is monotone in `K` and closed under unions, so sums, commutators and nests go through as upstream's
(`GF.SP2.nest_suppC`, `R_suppC`, `word_suppC`), with `QUZp.splitT_suppZU`/`splitT_suppZin` for the split
and `QUZp.shellS_suppU` for the shells (cells `K ∪ tBook`, any `K`), and the residual's commutator with
`D = Σ_j d_j` atom by atom: exact atom meeting the shell's booking ⟹ inside the base (layers); exact atom
missing it ⟹ commutes; atom not inside the zone ⟹ supported on `phys Oh`; bare atom ⟹ `lk`.

* `hatC`, `hatC_mono`, `hatC_union`, `hatC_le`, `tiers`; `splitT_suppZin`, `splitT_hat`;
* `gd_hat`, `A_hat`, `Ahat_hat`, `nest_hat`, `commAtom_hat`, `R_hat`, `seed_hat`, `word_hat`;
* **`zinv_wstateZ`**, **`zinv_wPassC`**: `ZInv Z'` of the state after the completed pass;
* **`zpassC1_of`**: QUSv's hypothesis `ZPassC1 par W x Z` from `PassZ` at the padded zone
  `QUSv.zonePass1 Z x.Y`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUZp

open MBL ImbrieModel PX PX.RS I1FTens I1TCover PX.DT QUZf I1MSupp

variable {L : ℕ}

/-! ## 1. The cells that carry an item -/

/-- **The cells carrying an item with nominal cells `K`**: `K` itself when it lies in the zone, `K`
and the cells `O` given up otherwise. -/
def hatC (Z : Finset (Fin L)) (X : State L) (O K : Finset (Fin X.part.n)) : Finset (Fin X.part.n) :=
  if X.part.phys K ⊆ Z then K else K ∪ O

section Hat
variable {Z Z' : Finset (Fin L)} {X : State L} {O O' K K' : Finset (Fin X.part.n)}

theorem hatC_of_in (h : X.part.phys K ⊆ Z) : hatC Z X O K = K := ite_eq_left h

theorem hatC_of_out (h : ¬ X.part.phys K ⊆ Z) : hatC Z X O K = K ∪ O := ite_eq_right h

theorem self_sub_hatC : K ⊆ hatC Z X O K := by
  by_cases h : X.part.phys K ⊆ Z
  · rw [hatC_of_in h]
  · rw [hatC_of_out h]
    exact subset_union_left

theorem hatC_sub : hatC Z X O K ⊆ K ∪ O := by
  by_cases h : X.part.phys K ⊆ Z
  · rw [hatC_of_in h]
    exact subset_union_left
  · rw [hatC_of_out h]

theorem hatC_mono (h : K ⊆ K') : hatC Z X O K ⊆ hatC Z X O K' := by
  by_cases h' : X.part.phys K' ⊆ Z
  · rw [hatC_of_in h', hatC_of_in ((X.part.phys_mono h).trans h')]
    exact h
  · rw [hatC_of_out h']
    exact hatC_sub.trans (union_subset_union h subset_rfl)

theorem hatC_union : hatC Z X O K ∪ hatC Z X O K' ⊆ hatC Z X O (K ∪ K') :=
  union_subset (hatC_mono subset_union_left) (hatC_mono subset_union_right)

theorem hatC_le (hZ : Z' ⊆ Z) (hO : O ⊆ O') : hatC Z X O K ⊆ hatC Z' X O' K := by
  by_cases h' : X.part.phys K ⊆ Z'
  · rw [hatC_of_in h', hatC_of_in (h'.trans hZ)]
  · rw [hatC_of_out h']
    exact hatC_sub.trans (union_subset_union subset_rfl hO)

/-- **Both tiers of the zone invariant from the one statement on `hatC`.** -/
theorem tiers (hd : Disjoint Z' (X.part.phys O')) {A : Op L}
    (hA : MFI.SupportedOn (X.part.phys (hatC Z' X O' K)) A) :
    MFI.SupportedOn (X.part.phys K ∪ Z'ᶜ) A ∧
      (X.part.phys K ⊆ Z' → MFI.SupportedOn (X.part.phys K) A) := by
  refine ⟨hA.mono ?_, fun hK => ?_⟩
  · refine (X.part.phys_mono hatC_sub).trans ?_
    rw [X.part.phys_union]
    refine union_subset_union subset_rfl fun y hy => ?_
    exact Finset.mem_compl.2 fun hyZ => Finset.disjoint_left.1 hd hyZ hy
  · rw [hatC_of_in hK] at hA
    exact hA

/-- **The one statement from the two tiers** (the cells given up contain every cell not inside the
zone). -/
theorem hat_of_tiers {A : Op L} (h1 : MFI.SupportedOn (X.part.phys K ∪ Zᶜ) A)
    (h2 : X.part.phys K ⊆ Z → MFI.SupportedOn (X.part.phys K) A) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) K)) A := by
  by_cases hK : X.part.phys K ⊆ Z
  · rw [hatC_of_in hK]
    exact h2 hK
  · rw [hatC_of_out hK, X.part.phys_union]
    exact h1.mono (union_subset_union subset_rfl (compl_sub_out Z X))

end Hat

/-! ## 2. The completed split on cells inside the zone, and on `hatC` -/

/-- **The completed split keeps the cells of a booking inside the zone** (no resolution, no gate
condition): the zone twin of `GF.SP2.splitT_suppC`. -/
theorem splitT_suppZin (par : I1FRun.Params) {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {Z : Finset (Fin L)} (h : FrS Z X F) (K : Finset (Fin X.part.n)) (hK : X.part.phys K ⊆ Z)
    {M : Op L} (hM : Loc (X.part.phys K) M) :
    Loc (X.part.phys K) (I1WTRun.splitT par X F gt M) := by
  have hgate : ∀ c, Loc (X.part.phys K) (X.gate c : Op L) ∨
      ∃ D, Loc D (X.gate c : Op L) ∧ Disjoint D (X.part.phys K) := by
    intro c
    by_cases hc : c ∈ K
    · exact Or.inl (Loc.mono ((h.fa c).2 ((X.part.cell_subset_phys hc).trans hK))
        (X.part.cell_subset_phys hc))
    · exact Or.inr ⟨_, (h.fa c).1,
        Finset.disjoint_union_left.2 ⟨QULfSplit.cell_disj_phys hc, compl_disj hK⟩⟩
  refine splitT_suppU par hgate ?_ hM
  intro P hP
  unfold coreList at hP
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hP
  obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc
  obtain ⟨c, hc⟩ := h.gcell Pc hPcF hne
  have hKc : clip L Pc.iv ⊆ X.part.cell c := (clip_mono (h.k3 Pc hPcF)).trans hc
  by_cases hcK : c ∈ K
  · left
    have hcZ : X.part.cell c ⊆ Z := (X.part.cell_subset_phys hcK).trans hK
    have hW : Loc (X.part.phys K) (wtab X (clip L Pc.iv)) :=
      Loc.mono (h.tabIn Pc hPc ⟨c, hKc, hcZ⟩) (hc.trans (X.part.cell_subset_phys hcK))
    show Loc (X.part.phys K) (tabSum X (clip L Pc.iv))
    rw [tabSum_eq_phys_wtab]
    exact (phys_zeroF h.fa K hK hW).2
  · right
    have hd : Disjoint (X.part.cell c) (X.part.phys K) := QULfSplit.cell_disj_phys hcK
    have hsub : X.part.cell c ∪ Zᶜ ⊆ (X.part.phys K)ᶜ := by
      intro y hy
      rw [Finset.mem_compl]
      intro hyU
      rcases Finset.mem_union.1 hy with h' | h'
      · exact Finset.disjoint_left.1 hd h' hyU
      · exact (Finset.mem_compl.1 h') (hK hyU)
    refine ⟨?_, ?_, Finset.disjoint_of_subset_left hKc hd⟩
    · show (tabSum X (clip L Pc.iv)).IsHermitian
      rw [tabSum_eq_phys_wtab]
      exact phys_herm X (wtab_star h.herm _)
    · show Loc (X.part.phys K)ᶜ (tabSum X (clip L Pc.iv))
      rw [tabSum_eq_phys_wtab]
      exact phys_loc_out h.fa K hK (Loc.mono (h.tabOut Pc hPc c hc) hsub)

/-- **The completed split keeps the cells `hatC`.** -/
theorem splitT_hat (par : I1FRun.Params) {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {Z : Finset (Fin L)} (h : FrS Z X F) (K : Finset (Fin X.part.n)) {M : Op L}
    (hM : MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) K)) M) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) K)) (I1WTRun.splitT par X F gt M) := by
  by_cases hK : X.part.phys K ⊆ Z
  · rw [hatC_of_in hK] at hM ⊢
    exact splitT_suppZin par h K hK hM
  · rw [hatC_of_out hK] at hM ⊢
    exact splitT_suppZU par h _ subset_union_right hM

/-! ## 3. The hypotheses of the pass and the operators of the pass -/

/-- **The hypotheses of the completed pass in zone form** at the state `X` before the pass (register
`F`, gate table `gt`): old zone `Z`, new zone `Z'`, cells given up `Oh`. -/
structure PassZ (par : I1FRun.Params) (P : PX.Params) (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (Z Z' : Finset (Fin L)) (Oh : Finset (Fin X.part.n)) : Prop where
  /-- the support-level frame clauses in zone form -/
  frs : FrS Z X F
  /-- the zone invariant before the pass -/
  zinv : QUSv.ZInv Z X
  /-- (J2), metadata: the booking of a record is a booking -/
  ordBk : ∀ i, X.part.IsBooking (X.ord.entry i).book
  /-- metadata: positive atoms have interval bookings -/
  posIv : PosIval X
  /-- bare atoms act on their sites -/
  bare : ∀ j src, (X.atom j).kind = .bare src → MFI.SupportedOn (bareSites src) (X.atom j).op
  /-- (J8), metadata: a table is booked on one cell -/
  tabOne : ∀ j, (X.atom j).IsTable → ∃ c, (X.atom j).book = {c}
  hZ : Z' ⊆ Z
  /-- the cells given up contain every cell not inside the old zone -/
  hO : outCells Z X ⊆ Oh
  /-- and the booking of every atom not inside the old zone -/
  leave : ∀ j, ¬ X.part.phys (X.atom j).book ⊆ Z → (X.atom j).book ⊆ Oh
  /-- the new zone misses the cells given up -/
  dis : Disjoint Z' (X.part.phys Oh)
  /-- the bare buffer: a bare atom commutes with a shell, or lies in the cells carrying the residual of
  the shell's principal -/
  lk : ∀ j src, (X.atom j).kind = .bare src → ∀ i, ∀ t ∈ Weak.shells X i,
    Commute (X.atom j).op ((I1WTRun.compPrimT par P F gt X).A i t) ∨
      bareSites src ⊆ X.part.phys (hatC Z' X Oh (Weak.base X i))

section Pass
variable {par : I1FRun.Params} {P : PX.Params} {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
  {Z Z' : Finset (Fin L)} {Oh : Finset (Fin X.part.n)}

/-- A record acts on the cells `hatC` of its booking. -/
theorem ord_hat (h : PassZ par P X F gt Z Z' Oh) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      (X.ord.entry i).op :=
  hat_of_tiers (h.zinv.ord i) (h.zinv.ordIn i)

/-- The completed split of a record acts on the cells `hatC` of its booking. -/
theorem gd_hat (h : PassZ par P X F gt Z Z' Oh) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      ((I1WTRun.compPrimT par P F gt X).gd i) :=
  splitT_hat par h.frs _ (ord_hat h i)

/-- The completed shell of an admissible index acts on the cells `hatC` of its booking. -/
theorem A_hat (h : PassZ par P X F gt Z Z' Oh) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)))
      ((I1WTRun.compPrimT par P F gt X).A i t) := by
  have hF := ord_hat h i
  have hg : MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      (Weak.goff X i) := by
    have hd := CrowdedRun.diagonal_supported hF
    intro j hj Q
    exact (hF j hj Q).sub_right (hd j hj Q)
  have hs := shellS_suppU P (I1WPrim.coreUnits F gt) ht (h.ordBk i) h.posIv hg
  refine hs.mono (X.part.phys_mono (union_subset (hatC_mono (book_sub_tBook X i t)) self_sub_hatC))

variable (lng : X.ord.idx → Prop)

theorem Ahat_hat (h : PassZ par P X F gt Z Z' Oh)
    (x : FC.AccIx P X (I1WTRun.compPrimT par P F gt X) lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.tBook X x.1.1 x.1.2)))
      (I1WPass.Ahat P X (I1WTRun.compPrimT par P F gt X) x.1.1 x.1.2) :=
  WeakB.supp_smul _ ((A_hat h (GF.SP2.acc_memC P _ lng x).2).mono
    (X.part.phys_mono (hatC_le h.hZ h.hO)))

/-- **Nested commutators**: a seed on the cells `hatC K` gives a nest on the cells `hatC` of `K` and
the shells' bookings. -/
theorem nest_hat (h : PassZ par P X F gt Z Z' Oh) :
    ∀ (m : ℕ) (w : Fin m → FC.AccIx P X (I1WTRun.compPrimT par P F gt X) lng)
      (K : Finset (Fin X.part.n)) (F₀ : Op L),
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh K)) F₀ →
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh
          (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2)))
        (FC.nest P X (I1WTRun.compPrimT par P F gt X) lng F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hF
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact hF
  | succ m ih =>
    intro w K F₀ hF
    have hF' : MFI.SupportedOn (X.part.phys (hatC Z' X Oh (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2)))
        (comm (I1WPass.Ahat P X (I1WTRun.compPrimT par P F gt X) (w 0).1.1 (w 0).1.2) F₀) := by
      refine (WeakB.supp_comm (Ahat_hat lng h (w 0)) hF).mono ?_
      rw [← X.part.phys_union, Finset.union_comm]
      exact X.part.phys_mono hatC_union
    rw [GF.SP2.union_consC, GF.SP2.nest_consC]
    exact ih (fun i : Fin m => w i.succ) _ _ hF'

/-- **The commutator of a shell with one atom** lies on the cells carrying the residual. -/
theorem commAtom_hat (h : PassZ par P X F gt Z Z' Oh) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (j : X.aIdx) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i)))
      (comm ((I1WTRun.compPrimT par P F gt X).A i t) (X.atom j).op) := by
  have hA := A_hat h ht
  have htb : Weak.tBook X i t ⊆ Weak.base X i := tBook_sub_base (h.ordBk i) ht
  have hAb : X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono htb))
  -- the non-bare atoms, given that an atom meeting the shell's booking lies in the base
  have key : (((X.atom j).book ∩ Weak.tBook X i t).Nonempty → (X.atom j).book ⊆ Weak.base X i) →
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i)))
        (comm ((I1WTRun.compPrimT par P F gt X).A i t) (X.atom j).op) := by
    intro hin
    by_cases hjZ : X.part.phys (X.atom j).book ⊆ Z
    · have hd := h.zinv.atomIn j hjZ
      by_cases hm : ((X.atom j).book ∩ hatC Z X (outCells Z X) (Weak.tBook X i t)).Nonempty
      · -- an exact atom meeting the shell: it meets the booking itself, hence lies in the base
        have hm' : ((X.atom j).book ∩ Weak.tBook X i t).Nonempty := by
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
    · -- an atom not inside the old zone: supported on the cells given up
      have hd : MFI.SupportedOn (X.part.phys Oh) (X.atom j).op :=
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
  · rcases h.lk j src hk i t ht with hc | hs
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

/-- **The residual** acts on the cells `hatC` of the base (W8 in zone form). -/
theorem R_hat (h : PassZ par P X F gt Z Z' Oh) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (Weak.base X i)))
      (FC.R P X (I1WTRun.compPrimT par P F gt X) lng i) := by
  have hbase : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono (book_sub_base' X i)))
  unfold FC.R
  split_ifs with hl
  · exact (ord_hat h i).mono hbase
  · refine IntervalAverage.SupportedOn.add' (((ord_hat h i).sub (gd_hat h i)).mono hbase) ?_
    unfold I1WPass.Aghat I1WPass.Ahat
    rw [comm_sum_left]
    refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
    rw [comm_smul_left]
    refine WeakB.supp_smul _ ?_
    unfold State.D
    rw [comm_sum_right]
    exact IntervalAverage.SupportedOn.sum' _ fun j _ =>
      commAtom_hat h (Finset.mem_filter.1 ht).1 j

/-- **A seed** acts on the cells `hatC` of its booking. -/
theorem seed_hat (h : PassZ par P X F gt Z Z' Oh)
    (s : FC.Seed P X (I1WTRun.compPrimT par P F gt X) lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (FC.sBook P X _ lng s))) (FC.sOp P X _ lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hle : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (X.ord.entry i).book) :=
    X.part.phys_mono (hatC_le h.hZ h.hO)
  have hbase : X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book) ⊆
      X.part.phys (hatC Z' X Oh (Weak.base X i)) :=
    X.part.phys_mono ((hatC_le h.hZ h.hO).trans (hatC_mono (book_sub_base' X i)))
  cases κ
  · exact (ord_hat h i).mono hle
  · exact (gd_hat h i).mono hle
  · exact ((ord_hat h i).sub (gd_hat h i)).mono hle
  · exact R_hat lng h i
  · exact (ord_hat h i).mono hbase

/-- **A word** acts on the cells `hatC` of its booking. -/
theorem word_hat (h : PassZ par P X F gt Z Z' Oh)
    (w : FC.Word P X (I1WTRun.compPrimT par P F gt X) lng) :
    MFI.SupportedOn (X.part.phys (hatC Z' X Oh (FC.wBook P X _ lng w))) (FC.wOp P X _ lng w) :=
  WeakB.supp_smul _ (nest_hat lng h w.1 w.2.1.2 _ _ (seed_hat lng h w.2.1.1))

/-! ## 4. The zone invariant after the pass -/

/-- **The completed pass in zone form (state level).** Under `PassZ`, the state after the completed pass
with ANY refusal predicate satisfies the zone invariant at the new zone `Z'`. -/
theorem zinv_wstateZ (h : PassZ par P X F gt Z Z' Oh) :
    QUSv.ZInv Z' (FC.wstateZ P X (I1WTRun.compPrimT par P F gt X) lng) := by
  have h0 := h.zinv.anti h.hZ
  have hpend : ∀ q, MFI.SupportedOn (X.part.phys (hatC Z' X Oh (X.pend.entry q).base))
      (X.pend.entry q).op := fun q =>
    (hat_of_tiers (h.zinv.pend q) (h.zinv.pendIn q)).mono (X.part.phys_mono (hatC_le h.hZ h.hO))
  -- the pending records after the pass, one statement for both tiers
  have hP : ∀ q : (FC.pendWZ P X (I1WTRun.compPrimT par P F gt X) lng).idx,
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh
          ((FC.pendWZ P X (I1WTRun.compPrimT par P F gt X) lng).entry q).base))
        ((FC.pendWZ P X (I1WTRun.compPrimT par P F gt X) lng).entry q).op := by
    rintro ((q | i | w | w) | z)
    · exact hpend q
    · exact R_hat lng h i.1
    · exact word_hat lng h w.1
    · exact WeakB.supp_smul _ (nest_hat lng h w.1 w.2.1.2 _ _ (hpend w.2.1.1))
    · exact WeakB.supp_smul _ (nest_hat lng h z.1 z.2.1.2 _ _ (R_hat lng h z.2.1.1.1))
  have hOrd : ∀ i : (FC.ordW' P X (I1WTRun.compPrimT par P F gt X) lng).idx,
      MFI.SupportedOn (X.part.phys (hatC Z' X Oh
          ((FC.ordW' P X (I1WTRun.compPrimT par P F gt X) lng).entry i).book))
        ((FC.ordW' P X (I1WTRun.compPrimT par P F gt X) lng).entry i).op := by
    rintro (i | w)
    · exact (ord_hat h i.1).mono (X.part.phys_mono (hatC_le h.hZ h.hO))
    · exact word_hat lng h w.1
  refine ⟨fun i => (tiers h.dis (hOrd i)).1, fun i => (tiers h.dis (hOrd i)).2,
    fun q => (tiers h.dis (hP q)).1, fun q => (tiers h.dis (hP q)).2, ?_, ?_⟩
  · rintro (j | ⟨i, hi⟩)
    · exact h0.atom j
    · exact (tiers h.dis ((gd_hat h i).mono (X.part.phys_mono (hatC_le h.hZ h.hO)))).1
  · rintro (j | ⟨i, hi⟩)
    · exact h0.atomIn j
    · exact (tiers h.dis ((gd_hat h i).mono (X.part.phys_mono (hatC_le h.hZ h.hO)))).2

end Pass

/-- **The completed pass of the run in zone form.** `ZInv Z'` of `FC.wPassC par W x` from `PassZ` at the
state `x` before the pass. -/
theorem zinv_wPassC (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L}
    {Z Z' : Finset (Fin L)} {Oh : Finset (Fin x.Y.st.part.n)}
    (h : PassZ par W.P x.Y.st x.F x.gt Z Z' Oh) :
    QUSv.ZInv Z' (PX.FC.wPassC par W x).st :=
  zinv_wstateZ (I1JPass.IsLongF W.P x.Y.st) h

/-- **QUSv's hypothesis `ZPassC1`** (the completed pass maps `ZInv Z` to `ZInv` at the padded zone
`zonePass1 Z x.Y`) from `PassZ` at that zone. -/
theorem zpassC1_of (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L} {Z : Finset (Fin L)}
    {Oh : Finset (Fin x.Y.st.part.n)}
    (h : QUSv.ZInv Z x.Y.st → PassZ par W.P x.Y.st x.F x.gt Z (QUSv.zonePass1 Z x.Y) Oh) :
    QUSv.ZPassC1 par W x Z := fun hz => zinv_wPassC par W (h hz)

end QUZp
