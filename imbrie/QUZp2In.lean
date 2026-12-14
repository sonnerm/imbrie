import imbrie.QUZp1Out
import imbrie.ext.heavy_tail.Localized
import imbrie.I1WPass

/-! # QUZp2In · C5 of `QU_PLAN_COLLAR.md` §4 C: the exact half of the zone invariant after the pass

Block `QUZp2` of D2; log `imbrie/QU_ZP2_log.md`.

**Route (i), not (ii).** The plan prefers a self-comparison with the zeroed surrogate (C5 (ii)): the item
of `pass X` and the item of `pass (zero Z X)` with the same name. The index types are NOT the same: the
seeds of kind `res`/`long` (`FC.ValidSeed`, through `FC.seeds`: `R i ≠ 0`) and the zero seeds
(`FC.ZSeed`: `R i = 0`) read the VALUE of the residual, which differs between `X` and `zero Z X` at the
records not booked inside `Z`; so `FC.Word`, `FC.RWord`, `FC.OWord`, `FC.ZWord` and the ledgers' index
types of the two passes differ (not `rfl`, and not even propositionally equal in general). We take
route (i): the upstream lemmas `GF.SP2.seed_suppC`, `word_suppC`, `seed_commC`, `shells_ECC`,
`word_commC`, `R_suppC`, `R_commC`, `nest_suppC`, `nest_commC`, `sinv_wstateZC` restated with the
hypotheses asked only at the constituents of an item booked inside the new zone.

Generic form (any primitives `π`, any refusal `lng`): `InHyp` = C4's `OutHyp` (zone invariant, `DiagZ`,
`J5Z`, outer primitives, metadata, the new zone `Z'`) plus: bare atoms diagonal, the split of a record
booked inside `Z'` exact and diagonal, the shells of a record booked inside `Z` exact. The one point
beyond the upstream proofs: an atom NOT booked inside `Z` acts on its booking plus `Zᶜ`, both disjoint
from `Z'` (`OutHyp.atomOff`), so it commutes with every shell booked inside `Z'` and drops out of the
residual (`InHyp.comm_out`); so no global (F-c), no global support of atoms is read.

Results: `ZIn` (the `…In` fields of `QUSv.ZInv`), `zin_wstateZ`, `dg_wstateZ`, `j5_wstateZ`, and
**`zinv_wstateZ`** (C4 + C5: `ZInv`, `DiagZ`, `J5Z` at the new zone after `FC.wstateZ`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW
open I1WPass (Prim)

variable {L : ℕ}

namespace P2

/-- Operators with disjoint supports commute. -/
theorem commute_disj {S T : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn S A)
    (hB : MFI.SupportedOn T B) (hd : Disjoint S T) : Commute A B :=
  HeavyTail.commute_of_localized S T A B (IntervalAverage.localize_eq_of_supported hA)
    (IntervalAverage.localize_eq_of_supported hB)
    (fun _ hj hj' => absurd hj' (Finset.disjoint_left.mp hd hj))
    (fun _ hj hj' => absurd hj' (Finset.disjoint_left.mp hd hj))

section Generic
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop)

theorem tBook_sub {m : ℕ} (K : Finset (Fin X.part.n)) (w : Fin m → FC.AccIx P X π lng) (i : Fin m) :
    Weak.tBook X (w i).1.1 (w i).1.2 ⊆ K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2 :=
  (subset_biUnion_of_mem (fun i => Weak.tBook X (w i).1.1 (w i).1.2) (mem_univ i)).trans
    subset_union_right

/-- **Nested commutators of exactly supported shells** (the hypothesis only at the word's shells). -/
theorem nest_in : ∀ (m : ℕ) (w : Fin m → FC.AccIx P X π lng) (K : Finset (Fin X.part.n)) (F₀ : Op L),
    (∀ i, MFI.SupportedOn (X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2))
      (I1WPass.Ahat P X π (w i).1.1 (w i).1.2)) →
    MFI.SupportedOn (X.part.phys K) F₀ →
    MFI.SupportedOn (X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2))
      (FC.nest P X π lng F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ _ hF
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact hF
  | succ m ih =>
    intro w K F₀ hA hF
    have hF' : MFI.SupportedOn (X.part.phys (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2))
        (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀) := by
      refine (WeakB.supp_comm (hA 0) hF).mono ?_
      rw [X.part.phys_union, Finset.union_comm]
    have := ih (fun i : Fin m => w i.succ) _ _ (fun i => hA i.succ) hF'
    rw [P1.union_consF, P1.nest_consF]
    exact this

/-- **Nested commutators commute with `d`** when each shell of the word and the seed do. -/
theorem nest_comm {d : Op L} : ∀ {m : ℕ} (w : Fin m → FC.AccIx P X π lng),
    (∀ i, Commute d (I1WPass.Ahat P X π (w i).1.1 (w i).1.2)) → ∀ F₀ : Op L, Commute d F₀ →
    Commute d (FC.nest P X π lng F₀ w) := by
  intro m
  induction m with
  | zero => intro w _ F₀ hF; exact hF
  | succ m ih =>
    intro w hA F₀ hF
    rw [P1.nest_consF]
    exact ih (fun i : Fin m => w i.succ) (fun i => hA i.succ) _ (WeakB.commute_comm (hA 0) hF)

end Generic

end P2

/-! ## C5, generic form -/

section C5
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) {Z Z' : Finset (Fin L)}

/-- **The hypotheses of the exact half** (C5): C4's `OutHyp`, bare atoms diagonal, the split of a record
booked inside the new zone `Z'` exact and diagonal, the shells of a record booked inside `Z` exact. -/
structure InHyp : Prop where
  out : OutHyp P π (Z := Z) (Z' := Z')
  bareD : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag
  gdIn : ∀ i, X.part.phys (X.ord.entry i).book ⊆ Z' →
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (π.gd i) ∧ (π.gd i).IsDiag
  AIn : ∀ i t, t ∈ Weak.shells X i → X.part.phys (X.ord.entry i).book ⊆ Z →
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (π.A i t)

/-- **The exact half of the zone invariant** (the `…In` fields of `QUSv.ZInv`). -/
structure ZIn (Z : Finset (Fin L)) (X : State L) : Prop where
  ord : ∀ i, X.part.phys (X.ord.entry i).book ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op
  pend : ∀ q, X.part.phys (X.pend.entry q).base ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op
  atom : ∀ j, X.part.phys (X.atom j).book ⊆ Z →
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op

variable {P π lng}

theorem book_base (i : X.ord.idx) :
    X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
  X.part.phys_mono (I1MSupp.book_sub_base' X i)

theorem InHyp.Ahat_in (h : InHyp P π (Z := Z) (Z' := Z')) (x : FC.AccIx P X π lng)
    (hx : X.part.phys (Weak.tBook X x.1.1 x.1.2) ⊆ Z') :
    MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2)) (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  WeakB.supp_smul _ (h.AIn _ _ (P1.acc_memF P π lng x).2
    ((X.part.phys_mono (I1MSupp.book_sub_tBook X _ _)).trans (hx.trans h.out.sub)))

theorem InHyp.Ahat_comm (h : InHyp P π (Z := Z) (Z' := Z')) (x : FC.AccIx P X π lng) {d : Op L}
    (hd : d.IsDiag) (hEC : ShellA.EC d (Weak.goff X x.1.1)) :
    Commute d (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  (h.out.Acomm _ _ d hd hEC).smul_right _

/-- **An atom not booked inside `Z` commutes with a shell booked inside `Z'`**: the atom acts on its
booking plus `Zᶜ`, both off `Z'`. -/
theorem InHyp.comm_out (h : InHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (htZ : X.part.phys (Weak.tBook X i t) ⊆ Z') {j : X.aIdx}
    (hj : ¬ X.part.phys (X.atom j).book ⊆ Z) : comm (π.A i t) (X.atom j).op = 0 := by
  have hA := h.AIn i t ht ((X.part.phys_mono (I1MSupp.book_sub_tBook X i t)).trans (htZ.trans h.out.sub))
  apply I1MSupp.comm_eq_zero
  refine P2.commute_disj (h.out.z.atom j) hA ?_
  rw [Finset.disjoint_union_left]
  exact ⟨(h.out.atomOff j hj).mono_right htZ, disjoint_compl_left.mono_right (htZ.trans h.out.sub)⟩

/-- **One term of `[Â_g, D]` for a record `g` whose base lies in `Z'`** acts on the base (exact). -/
theorem InHyp.commA_in (h : InHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) (hb : X.part.phys (Weak.base X i) ⊆ Z') (j : X.aIdx) :
    MFI.SupportedOn (X.part.phys (Weak.base X i)) (comm (π.A i t) (X.atom j).op) := by
  have hbb := book_base (X := X) i
  have hiZ : X.part.phys (X.ord.entry i).book ⊆ Z := (hbb.trans hb).trans h.out.sub
  have htb : X.part.phys (Weak.tBook X i t) ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (I1MSupp.tBook_sub_base (h.out.bk i) ht)
  have hA := h.AIn i t ht hiZ
  by_cases hj : X.part.phys (X.atom j).book ⊆ Z
  swap
  · rw [h.comm_out ht (htb.trans hb) hj]
    exact IntervalAverage.supportedOn_zero _
  have hjx := h.out.z.atomIn j hj
  rcases hk : (X.atom j).kind with src | ⟨p, x0, α, I0⟩ | ⟨K, ρ⟩
  · -- bare
    obtain ⟨hs, hsb⟩ := h.out.bare j src hk
    have hsZ : bareSites src ⊆ Z := hsb.trans hj
    by_cases hd : Disjoint (bareSites src) (X.part.phys (X.ord.entry i).book)
    · rw [h.out.comm_zero t hj hs hsZ hd]
      exact IntervalAverage.supportedOn_zero _
    by_cases hin : bareSites src ⊆ X.part.phys (X.ord.entry i).book
    · exact (WeakB.supp_comm hA hs).mono (union_subset htb (hin.trans hbb))
    · have hc' := h.out.j5.ord j src i hk hiZ hin
      rw [I1MSupp.comm_eq_zero (h.out.Acomm i t _ (h.out.dg j hj)
        (I1MSupp.EC_of_comm (h.out.dg j hj) hc'))]
      exact IntervalAverage.supportedOn_zero _
  · -- positive
    by_cases hm : ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty
    · have hsub : X.part.phys (X.atom j).book ⊆ X.part.phys (Weak.base X i) :=
        X.part.phys_mono ((I1MSupp.pos_sub_layer X ⟨p, x0, α, I0, hk⟩ hm).trans
          (I1MSupp.layer_sub_base X i))
      exact (WeakB.supp_comm hA hjx).mono (union_subset htb hsub)
    · have hdisj : Disjoint (X.part.phys (X.atom j).book) (X.part.phys (X.ord.entry i).book) := by
        refine I1MPass.disj_phys _ ?_
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hm
      rw [h.out.comm_zero t hj hjx hj hdisj]
      exact IntervalAverage.supportedOn_zero _
  · -- table
    obtain ⟨c, hcj⟩ := h.out.table j ⟨K, ρ, hk⟩
    by_cases hd : Disjoint (X.part.phys (X.atom j).book) (X.part.phys (X.ord.entry i).book)
    · rw [h.out.comm_zero t hj hjx hj hd]
      exact IntervalAverage.supportedOn_zero _
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hd
    have hcy : X.part.cellOf y = c := X.part.cellOf_eq (hcj hy1)
    have hcb : c ∈ (X.ord.entry i).book := by
      rw [← hcy]
      exact X.part.mem_phys.1 hy2
    have hsub : X.part.phys (X.atom j).book ⊆ X.part.phys (Weak.base X i) :=
      (hcj.trans (X.part.cell_subset_phys hcb)).trans hbb
    exact (WeakB.supp_comm hA hjx).mono (union_subset htb hsub)

/-- **The residual of a record whose base lies in `Z'`** acts on its base. -/
theorem InHyp.R_in (h : InHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx}
    (hb : X.part.phys (Weak.base X i) ⊆ Z') :
    MFI.SupportedOn (X.part.phys (Weak.base X i)) (FC.R P X π lng i) := by
  have hbb := book_base (X := X) i
  have hi' : X.part.phys (X.ord.entry i).book ⊆ Z' := hbb.trans hb
  have hF := h.out.z.ordIn i (hi'.trans h.out.sub)
  unfold FC.R
  split_ifs with hl
  · exact hF.mono hbb
  · refine IntervalAverage.SupportedOn.add' ((hF.sub (h.gdIn i hi').1).mono hbb) ?_
    unfold I1WPass.Aghat
    rw [I1MSupp.comm_sum_left]
    refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
    unfold I1WPass.Ahat
    rw [I1MSupp.comm_smul_left]
    refine WeakB.supp_smul _ ?_
    unfold State.D
    rw [I1MSupp.comm_sum_right]
    refine IntervalAverage.SupportedOn.sum' _ fun j _ => ?_
    exact h.commA_in (mem_filter.1 ht).1 hb j

/-- **The residual of a record whose base lies in `Z'` commutes with a diagonal `d` commuting with the
record** (in-zone `R_commC`: the atoms off the zone drop out of `[Â_g, D]`). -/
theorem InHyp.R_comm (h : InHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx}
    (hb : X.part.phys (Weak.base X i) ⊆ Z') {d : Op L} (hd : d.IsDiag)
    (hF : Commute d (X.ord.entry i).op) : Commute d (FC.R P X π lng i) := by
  have hi' : X.part.phys (X.ord.entry i).book ⊆ Z' := (book_base i).trans hb
  unfold FC.R
  split_ifs with hl
  · exact hF
  · refine Commute.add_right (hF.sub_right (WeakB.commute_diag hd (h.gdIn i hi').2)) ?_
    unfold I1WPass.Aghat
    rw [I1MSupp.comm_sum_left]
    refine Commute.sum_right _ _ _ fun t ht => ?_
    unfold I1WPass.Ahat
    rw [I1MSupp.comm_smul_left]
    refine Commute.smul_right ?_ _
    unfold State.D
    rw [I1MSupp.comm_sum_right]
    refine Commute.sum_right _ _ _ fun j _ => ?_
    have ht' := (mem_filter.1 ht).1
    have htZ : X.part.phys (Weak.tBook X i t) ⊆ Z' :=
      (X.part.phys_mono (I1MSupp.tBook_sub_base (h.out.bk i) ht')).trans hb
    by_cases hj : X.part.phys (X.atom j).book ⊆ Z
    · exact WeakB.commute_comm (h.out.Acomm i t d hd (I1MSupp.EC_of_comm hd hF))
        (WeakB.commute_diag hd (h.out.dg j hj))
    · rw [h.comm_out ht' htZ hj]
      exact Commute.zero_right d

/-- Seeds booked inside `Z'`: exact. -/
theorem InHyp.seed_in (h : InHyp P π (Z := Z) (Z' := Z')) (s : FC.Seed P X π lng)
    (hs : X.part.phys (FC.sBook P X π lng s) ⊆ Z') :
    MFI.SupportedOn (X.part.phys (FC.sBook P X π lng s)) (FC.sOp P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hbb := book_base (X := X) i
  cases κ
  · exact h.out.z.ordIn i (hs.trans h.out.sub)
  · exact (h.gdIn i hs).1
  · exact (h.out.z.ordIn i (hs.trans h.out.sub)).sub (h.gdIn i hs).1
  · exact h.R_in hs
  · exact (h.out.z.ordIn i ((hbb.trans hs).trans h.out.sub)).mono hbb

/-- Seeds booked inside `Z'` commute with the bare atoms that are not inside them. -/
theorem InHyp.seed_comm (h : InHyp P π (Z := Z) (Z' := Z')) (s : FC.Seed P X π lng)
    (hs : X.part.phys (FC.sBook P X π lng s) ⊆ Z') {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src) (hout : ¬ bareSites src ⊆ X.part.phys (FC.sBook P X π lng s)) :
    Commute (X.atom j).op (FC.sOp P X π lng s) := by
  have hsub : X.part.phys (X.ord.entry s.1.1).book ⊆ X.part.phys (FC.sBook P X π lng s) :=
    X.part.phys_mono (GF.SP2.sBook_subC P π lng s)
  have hout' : ¬ bareSites src ⊆ X.part.phys (X.ord.entry s.1.1).book := fun hs' =>
    hout (hs'.trans hsub)
  have hiZ' : X.part.phys (X.ord.entry s.1.1).book ⊆ Z' := hsub.trans hs
  have hF := h.out.j5.ord j src s.1.1 hj (hiZ'.trans h.out.sub) hout'
  have hdj := h.bareD j src hj
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hF
  · exact WeakB.commute_diag hdj (h.gdIn i hiZ').2
  · exact hF.sub_right (WeakB.commute_diag hdj (h.gdIn i hiZ').2)
  · exact h.R_comm hs hdj hF
  · exact hF

/-- Every shell of a nest booked inside `Z'` sees a bare atom not inside the nest entrywise commuting
with its `g^off`. -/
theorem InHyp.shells_EC (h : InHyp P π (Z := Z) (Z' := Z')) {m : ℕ} (ws : Fin m → FC.AccIx P X π lng)
    {K : Finset (Fin X.part.n)}
    (hK : X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2) ⊆ Z')
    {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆
      X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2)) :
    ∀ i, ShellA.EC (X.atom j).op (Weak.goff X (ws i).1.1) := by
  intro i
  have hsub : X.part.phys (X.ord.entry (ws i).1.1).book ⊆
      X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2) :=
    X.part.phys_mono ((I1MSupp.book_sub_tBook X _ (ws i).1.2).trans (P2.tBook_sub P π lng K ws i))
  exact I1MSupp.EC_of_comm (h.bareD j src hj)
    (h.out.j5.ord j src _ hj ((hsub.trans hK).trans h.out.sub) fun hs => hout (hs.trans hsub))

theorem InHyp.shells_in (h : InHyp P π (Z := Z) (Z' := Z')) {m : ℕ} (ws : Fin m → FC.AccIx P X π lng)
    {K : Finset (Fin X.part.n)}
    (hK : X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2) ⊆ Z') (i : Fin m) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X (ws i).1.1 (ws i).1.2))
      (I1WPass.Ahat P X π (ws i).1.1 (ws i).1.2) :=
  h.Ahat_in _ ((X.part.phys_mono (P2.tBook_sub P π lng K ws i)).trans hK)

/-- Words booked inside `Z'`: exact. -/
theorem InHyp.word_in (h : InHyp P π (Z := Z) (Z' := Z')) (w : FC.Word P X π lng)
    (hw : X.part.phys (FC.wBook P X π lng w) ⊆ Z') :
    MFI.SupportedOn (X.part.phys (FC.wBook P X π lng w)) (FC.wOp P X π lng w) :=
  WeakB.supp_smul _ (P2.nest_in P π lng w.1 w.2.1.2 _ _ (h.shells_in w.2.1.2 hw)
    (h.seed_in w.2.1.1 ((X.part.phys_mono subset_union_left).trans hw)))

/-- Words booked inside `Z'` commute with the bare atoms that are not inside them. -/
theorem InHyp.word_comm (h : InHyp P π (Z := Z) (Z' := Z')) (w : FC.Word P X π lng)
    (hw : X.part.phys (FC.wBook P X π lng w) ⊆ Z') {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src) (hout : ¬ bareSites src ⊆ X.part.phys (FC.wBook P X π lng w)) :
    Commute (X.atom j).op (FC.wOp P X π lng w) := by
  have hs : X.part.phys (FC.sBook P X π lng w.2.1.1) ⊆ X.part.phys (FC.wBook P X π lng w) :=
    X.part.phys_mono subset_union_left
  exact (P2.nest_comm P π lng w.2.1.2
    (fun i => h.Ahat_comm _ (h.bareD j src hj) (h.shells_EC w.2.1.2 hw hj hout i)) _
    (h.seed_comm w.2.1.1 (hs.trans hw) hj fun hs' => hout (hs'.trans hs))).smul_right _

/-- **C5, supports**: every item of `FC.wstateZ` booked (based) inside the new zone acts on its booking. -/
theorem zin_wstateZ (h : InHyp P π (Z := Z) (Z' := Z')) : ZIn Z' (FC.wstateZ P X π lng) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w) hb
    · exact h.out.z.ordIn i.1 (hb.trans h.out.sub)
    · exact h.word_in w.1 hb
  · rintro ((q | i | w | w) | z) hb
    · exact h.out.z.pendIn q (hb.trans h.out.sub)
    · exact h.R_in hb
    · exact h.word_in w.1 hb
    · exact WeakB.supp_smul _ (P2.nest_in P π lng w.1 w.2.1.2 _ _ (h.shells_in w.2.1.2 hb)
        (h.out.z.pendIn w.2.1.1 (((X.part.phys_mono subset_union_left).trans hb).trans h.out.sub)))
    · exact WeakB.supp_smul _ (P2.nest_in P π lng z.1 z.2.1.2 _ _ (h.shells_in z.2.1.2 hb)
        (h.R_in ((X.part.phys_mono subset_union_left).trans hb)))
  · rintro (j | ⟨i, hi⟩) hb
    · exact h.out.z.atomIn j (hb.trans h.out.sub)
    · exact (h.gdIn i hb).1

/-- **C5, `dg`**: the atoms of `FC.wstateZ` booked inside the new zone are diagonal. -/
theorem dg_wstateZ (h : InHyp P π (Z := Z) (Z' := Z')) : DiagZ Z' (FC.wstateZ P X π lng) := by
  rintro (j | ⟨i, hi⟩) hb
  · exact h.out.dg j (hb.trans h.out.sub)
  · exact (h.gdIn i hb).2

/-- **C5, `j5`**: (J5) for the records of `FC.wstateZ` booked (based) inside the new zone. -/
theorem j5_wstateZ (h : InHyp P π (Z := Z) (Z' := Z')) : J5Z Z' (FC.wstateZ P X π lng) := by
  refine ⟨?_, ?_⟩
  · rintro (j | ⟨i0, hi0⟩) src i hk hin hout
    · rcases i with i | w
      · exact h.out.j5.ord j src i.1 hk (hin.trans h.out.sub) hout
      · exact h.word_comm w.1 hin hk hout
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src q hk hb hout
    · rcases q with (q | i | w | w) | z
      · exact h.out.j5.pend j src q hk (hb.trans h.out.sub) hout
      · exact h.R_comm hb (h.bareD j src hk) (h.out.j5.ord j src i.1 hk
          (((book_base i.1).trans hb).trans h.out.sub) fun hs => hout (hs.trans (book_base i.1)))
      · exact h.word_comm w.1 hb hk hout
      · exact (P2.nest_comm P π lng w.2.1.2
          (fun i => h.Ahat_comm _ (h.bareD j src hk) (h.shells_EC w.2.1.2 hb hk hout i)) _
          (h.out.j5.pend j src w.2.1.1 hk
            (((X.part.phys_mono subset_union_left).trans hb).trans h.out.sub)
            fun hs => hout (hs.trans (X.part.phys_mono subset_union_left)))).smul_right _
      · have hzb : X.part.phys (Weak.base X z.2.1.1.1) ⊆ Z' :=
          (X.part.phys_mono subset_union_left).trans hb
        exact (P2.nest_comm P π lng z.2.1.2
          (fun i => h.Ahat_comm _ (h.bareD j src hk) (h.shells_EC z.2.1.2 hb hk hout i)) _
          (h.R_comm hzb (h.bareD j src hk) (h.out.j5.ord j src z.2.1.1.1 hk
            (((book_base _).trans hzb).trans h.out.sub)
            fun hs => hout (hs.trans (((book_base _).trans
              (X.part.phys_mono subset_union_left))))))).smul_right _
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk

/-- **C4 + C5, generic form**: the zone invariant, `DiagZ` and `J5Z` at the new zone after `FC.wstateZ`. -/
theorem zinv_wstateZ (h : InHyp P π (Z := Z) (Z' := Z')) :
    QUSv.ZInv Z' (FC.wstateZ P X π lng) ∧ DiagZ Z' (FC.wstateZ P X π lng) ∧
      J5Z Z' (FC.wstateZ P X π lng) :=
  ⟨zinv_of_out (zout_wstateZ h.out) (zin_wstateZ h).ord (zin_wstateZ h).pend (zin_wstateZ h).atom,
    dg_wstateZ h, j5_wstateZ h⟩

end C5

end QUZ
