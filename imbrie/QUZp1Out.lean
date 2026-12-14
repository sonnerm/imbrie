import imbrie.QUZp1Mono
import imbrie.QUSvRun
import imbrie.I1WRun
import imbrie.I1WPass

/-! # QUZp1Out · C4 of `QU_PLAN_COLLAR.md` §4 C: supports of the new items of the pass, outer half

Block `QUZp1` of D2; log `imbrie/QU_ZP1_log.md`.

Every item of the completed pass `FC.wPassC par W x` acts on its nominal support (physical booking;
base for a pending record) plus the sites off the zone after the pass. This is the half of
`QUSv.ZInv` without the `…In` fields (`ZOut`); the exact half is C5 (block `QUZp2`).

**The zone after the pass (DEVIATION from the plan's `zonePass1`)**: `zonePassR P Z Y` is
`QUSv.zonePass Z Y` (the zone minus the nominal supports of the ATOMS leaving it; no pad around atoms)
minus the sites within distance `1` of the booking of a SELECTED RECORD leaving it. The one-site leak of
C4 comes from a bare bond `(y, y+1)` with `y` in the booking of a selected record `g` that is NOT inside the
zone (so (J5) is not available for `g`) and `y + 1` outside it: `[Â_g, D]` acts on `y + 1`, which is
within `1` of the booking of `g`, a record, not an atom; `zonePass1`'s pad (around atoms) does not
remove it. A bare atom crossing the edge of a record INSIDE the zone commutes with it (`J5Z`), and a bare
atom leaving the zone is removed with its nominal support by `zonePass`; so no pad around atoms is needed.

Hypotheses beyond the bundle `ZC` and `RegF`: the zone is a union of cells (`cellInt Z X = Z`; any zone can
be replaced by its cellular interior, `ZC.cellInt`, `cellInt_idem`), bookings of records consecutive,
positive atoms on intervals (`PosIval`), the bare clause (bare atoms act on their sites, inside their
bookings: global, as in `I1MPass.SInv.bare`) and tables booked inside one cell (`QUGSep.TabBook` with
guards inside cells). All are metadata or global facts; none is a zone clause.

Results: `zout_wstateZ` (generic: any primitives with outer supports in the zone, any refusal),
**`zout_pass`** (the completed pass `FC.wPassC`), `zonePassR_sub`, `zinv_of_out`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW I1WRun
open I1WPass (Prim)

variable {L : ℕ}

/-- **The zone after the pass** (repair of the plan's `zonePass1`): `QUSv.zonePass` minus the sites within
distance `1` of the booking of a selected record that leaves the zone. -/
def zonePassR (P : Params) (Z : Finset (Fin L)) (Y : GState L) : Finset (Fin L) :=
  (QUSv.zonePass Z Y).filter fun y => ∀ i ∈ Weak.sel P Y.st,
    ¬ Y.st.part.phys (Y.st.ord.entry i).book ⊆ Z →
      ∀ z ∈ Y.st.part.phys (Y.st.ord.entry i).book, 1 < Nat.dist z.val y.val

theorem zonePassR_sub (P : Params) (Z : Finset (Fin L)) (Y : GState L) : zonePassR P Z Y ⊆ Z :=
  (filter_subset _ _).trans (QUSv.zonePass_sub Z Y)

/-- **The overhang of the pass at a box** (the budget of Step 0 in Lean form): with atoms of diameter
`≤ D`, cells of diameter `≤ C` and selected records booked on at most `Dr + 1` consecutive sites, a box
`Km` whose `R`-neighbourhood lies in `K` (`D + C ≤ R`, `Dr + 1 + C ≤ R`) lies in the zone after the pass
taken at the cellular interior of `K`. -/
theorem box_sub_zonePassR (P : Params) {Km K : Finset (Fin L)} {Y : GState L} {D C Dr R : ℕ}
    (hd : QLPass.AllDiam D Y)
    (hcell : ∀ c, ∀ a ∈ Y.st.part.cell c, ∀ b ∈ Y.st.part.cell c, b.val ≤ a.val + C)
    (hrec : ∀ i ∈ Weak.sel P Y.st, ∀ a ∈ Y.st.part.phys (Y.st.ord.entry i).book,
      ∀ b ∈ Y.st.part.phys (Y.st.ord.entry i).book, b.val ≤ a.val + Dr)
    (hR1 : D + C ≤ R) (hR2 : Dr + 1 + C ≤ R)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + R → x.val ≤ y.val + R → y ∈ K) :
    Km ⊆ zonePassR P (cellInt K Y.st) Y := by
  intro x hx
  -- a site whose cell reaches at most `R - C` from `x` has its cell inside `K`
  have hin : ∀ z : Fin L, z.val ≤ x.val + (R - C) → x.val ≤ z.val + (R - C) → z ∈ cellInt K Y.st := by
    intro z h1 h2
    rw [F.mem_cellInt]
    intro w hw
    have e1 := hcell _ w hw z (Y.st.part.mem_cellOf z)
    have e2 := hcell _ z (Y.st.part.mem_cellOf z) w hw
    exact hreach x hx w (by omega) (by omega)
  refine mem_filter.2 ⟨mem_filter.2 ⟨hin x (by omega) (by omega), fun j hj z hz => ?_⟩, ?_⟩
  · exact hin z (by have := hd j x hj z hz; omega) (by have := hd j z hz x hj; omega)
  · intro i hi hout z hz
    by_contra hle
    apply hout
    intro b hb
    have e1 := hrec i hi z hz b hb
    have e2 := hrec i hi b hb z hz
    unfold Nat.dist at hle
    exact hin b (by omega) (by omega)

/-- **The outer half of the zone invariant**: every item acts on its nominal support plus the sites off
the zone. -/
structure ZOut (Z : Finset (Fin L)) (X : State L) : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book ∪ Zᶜ) (X.ord.entry i).op
  pend : ∀ q, MFI.SupportedOn (X.part.phys (X.pend.entry q).base ∪ Zᶜ) (X.pend.entry q).op
  atom : ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book ∪ Zᶜ) (X.atom j).op

/-- The outer half and the exact half give the zone invariant. -/
theorem zinv_of_out {Z : Finset (Fin L)} {X : State L} (h : ZOut Z X)
    (hord : ∀ i, X.part.phys (X.ord.entry i).book ⊆ Z →
      MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op)
    (hpend : ∀ q, X.part.phys (X.pend.entry q).base ⊆ Z →
      MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op)
    (hatom : ∀ j, X.part.phys (X.atom j).book ⊆ Z →
      MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op) : QUSv.ZInv Z X :=
  ⟨h.ord, hord, h.pend, hpend, h.atom, hatom⟩

namespace P1

theorem bare_span {src : Fin L ⊕ Fin (L + 1)} {a b : Fin L} (ha : a ∈ bareSites src)
    (hb : b ∈ bareSites src) : b.val ≤ a.val + 1 := by
  rcases src with i | k
  · simp only [bareSites, Finset.mem_singleton] at ha hb
    subst ha hb
    omega
  · simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    omega

section Generic
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop)

theorem acc_memF (x : FC.AccIx P X π lng) :
    x.1.1 ∈ FC.short P X π lng ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold FC.accSet at h
  obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (mem_filter.1 ht).1⟩

theorem short_sel {i : X.ord.idx} (h : i ∈ FC.short P X π lng) : i ∈ Weak.sel P X :=
  (mem_filter.1 h).1

theorem nest_consF {m : ℕ} (F₀ : Op L) (w : Fin (m + 1) → FC.AccIx P X π lng) :
    FC.nest P X π lng F₀ w =
      FC.nest P X π lng (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀) (fun i : Fin m => w i.succ) := by
  unfold FC.nest
  rw [List.ofFn_succ]
  rfl

theorem union_consF {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → FC.AccIx P X π lng) :
    K ∪ univ.biUnion (fun i => Weak.tBook X (w i).1.1 (w i).1.2) =
      (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) ∪
        univ.biUnion (fun i : Fin m => Weak.tBook X (w i.succ).1.1 (w i.succ).1.2) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
  tauto

/-- **Nested commutators keep outer supports** (no booking needed). -/
theorem nest_out {V : Finset (Fin L)}
    (hAh : ∀ x : FC.AccIx P X π lng,
      MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2) ∪ V) (I1WPass.Ahat P X π x.1.1 x.1.2)) :
    ∀ (m : ℕ) (w : Fin m → FC.AccIx P X π lng) (K : Finset (Fin X.part.n)) (F₀ : Op L),
      MFI.SupportedOn (X.part.phys K ∪ V) F₀ →
      MFI.SupportedOn (X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) ∪ V)
        (FC.nest P X π lng F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hF
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact hF
  | succ m ih =>
    intro w K F₀ hF
    have hF' : MFI.SupportedOn (X.part.phys (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) ∪ V)
        (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀) := by
      refine (WeakB.supp_comm (hAh (w 0)) hF).mono ?_
      rw [X.part.phys_union]
      intro y hy
      simp only [Finset.mem_union] at hy ⊢
      tauto
    have := ih (fun i : Fin m => w i.succ) _ _ hF'
    rw [union_consF, nest_consF]
    exact this

end Generic

end P1

/-! ## C4, generic form -/

section C4
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) {Z Z' : Finset (Fin L)}

/-- **The hypotheses of C4 on a state, its primitives and the two zones.** -/
structure OutHyp : Prop where
  z : QUSv.ZInv Z X
  dg : DiagZ Z X
  j5 : J5Z Z X
  gd : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book ∪ Zᶜ) (π.gd i)
  A : ∀ i t, t ∈ Weak.shells X i → MFI.SupportedOn (X.part.phys (Weak.tBook X i t) ∪ Zᶜ) (π.A i t)
  Acomm : ∀ i t (d : Op L), d.IsDiag → ShellA.EC d (Weak.goff X i) → Commute d (π.A i t)
  bk : ∀ i, X.part.IsBooking (X.ord.entry i).book
  bare : ∀ j src, (X.atom j).kind = .bare src →
    MFI.SupportedOn (bareSites src) (X.atom j).op ∧ bareSites src ⊆ X.part.phys (X.atom j).book
  table : ∀ j, (X.atom j).IsTable → ∃ c, X.part.phys (X.atom j).book ⊆ X.part.cell c
  sub : Z' ⊆ Z
  atomOff : ∀ j, ¬ X.part.phys (X.atom j).book ⊆ Z → Disjoint (X.part.phys (X.atom j).book) Z'
  pad : ∀ i ∈ Weak.sel P X, ¬ X.part.phys (X.ord.entry i).book ⊆ Z →
    ∀ z ∈ X.part.phys (X.ord.entry i).book, ∀ y ∈ Z', 1 < Nat.dist z.val y.val

variable {P π lng}

theorem OutHyp.compl (h : OutHyp P π (Z := Z) (Z' := Z')) : Zᶜ ⊆ Z'ᶜ := compl_subset_compl.2 h.sub

/-- An atom booked inside the zone, acting on `T ⊆ Z` disjoint from the booking of `g`, commutes with
every shell of `g`. -/
theorem OutHyp.comm_zero (h : OutHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx} (t : ShellIx X.aIdx)
    {j : X.aIdx} (hj : X.part.phys (X.atom j).book ⊆ Z) {T : Finset (Fin L)}
    (hT : MFI.SupportedOn T (X.atom j).op) (hTZ : T ⊆ Z)
    (hd : Disjoint T (X.part.phys (X.ord.entry i).book)) :
    comm (π.A i t) (X.atom j).op = 0 := by
  have hEC : ShellA.EC (X.atom j).op (Weak.goff X i) := by
    refine ShellA.EC_of_agree hT fun u v hne y hy => ?_
    by_contra hneq
    exact hne ((CrowdedRun.entries_of_support (P1.goff_suppS (h.z.ord i))).zero u v
      fun hall => hneq (hall y fun hm => (Finset.mem_union.1 hm).elim
        (fun h1 => Finset.disjoint_left.mp hd hy h1) (fun h2 => (Finset.mem_compl.1 h2) (hTZ hy))))
  exact I1MSupp.comm_eq_zero (h.Acomm i t _ (h.dg j hj) hEC)

/-- **One term of `[Â_g, D]`** (selected `g`, admissible shell `t`, atom `j`) acts on the base of `g`
plus the sites off the zone after the pass. -/
theorem OutHyp.commA_atom (h : OutHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) (j : X.aIdx) :
    MFI.SupportedOn (X.part.phys (Weak.base X i) ∪ Z'ᶜ) (comm (π.A i t) (X.atom j).op) := by
  have hA := h.A i t ht
  have htb : X.part.phys (Weak.tBook X i t) ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (I1MSupp.tBook_sub_base (h.bk i) ht)
  have hbb : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (I1MSupp.book_sub_base' X i)
  have hc := h.compl
  -- the shell's support lies in the target
  have hAt : X.part.phys (Weak.tBook X i t) ∪ Zᶜ ⊆ X.part.phys (Weak.base X i) ∪ Z'ᶜ :=
    union_subset_union htb hc
  by_cases hj : X.part.phys (X.atom j).book ⊆ Z
  swap
  · refine (WeakB.supp_comm hA (h.z.atom j)).mono (union_subset hAt (union_subset ?_ ?_))
    · intro y hy
      exact mem_union_right _ (mem_compl.2 fun hy' => disjoint_left.mp (h.atomOff j hj) hy hy')
    · exact hc.trans subset_union_right
  have hjx := h.z.atomIn j hj
  rcases hk : (X.atom j).kind with src | ⟨p, x0, α, I0⟩ | ⟨K, ρ⟩
  · -- bare
    obtain ⟨hs, hsb⟩ := h.bare j src hk
    have hsZ : bareSites src ⊆ Z := hsb.trans hj
    by_cases hd : Disjoint (bareSites src) (X.part.phys (X.ord.entry i).book)
    · rw [h.comm_zero t hj hs hsZ hd]
      exact IntervalAverage.supportedOn_zero _
    by_cases hin : bareSites src ⊆ X.part.phys (X.ord.entry i).book
    · exact (WeakB.supp_comm hA hs).mono (union_subset hAt ((hin.trans hbb).trans subset_union_left))
    by_cases hiZ : X.part.phys (X.ord.entry i).book ⊆ Z
    · have hc' := h.j5.ord j src i hk hiZ hin
      rw [I1MSupp.comm_eq_zero (h.Acomm i t _ (h.dg j hj) (I1MSupp.EC_of_comm (h.dg j hj) hc'))]
      exact IntervalAverage.supportedOn_zero _
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    refine (WeakB.supp_comm hA hs).mono (union_subset hAt ?_)
    intro s hs'
    refine mem_union_right _ (mem_compl.2 fun hsZ' => ?_)
    have h1 := h.pad i hi hiZ z hz2 s hsZ'
    have e1 := P1.bare_span hz1 hs'
    have e2 := P1.bare_span hs' hz1
    unfold Nat.dist at h1
    omega
  · -- positive
    by_cases hm : ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty
    · have hsub : X.part.phys (X.atom j).book ⊆ X.part.phys (Weak.base X i) :=
        X.part.phys_mono ((I1MSupp.pos_sub_layer X ⟨p, x0, α, I0, hk⟩ hm).trans
          (I1MSupp.layer_sub_base X i))
      exact (WeakB.supp_comm hA hjx).mono (union_subset hAt (hsub.trans subset_union_left))
    · have hdisj : Disjoint (X.part.phys (X.atom j).book) (X.part.phys (X.ord.entry i).book) := by
        refine I1MPass.disj_phys _ ?_
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hm
      rw [h.comm_zero t hj hjx hj hdisj]
      exact IntervalAverage.supportedOn_zero _
  · -- table
    obtain ⟨c, hcj⟩ := h.table j ⟨K, ρ, hk⟩
    by_cases hd : Disjoint (X.part.phys (X.atom j).book) (X.part.phys (X.ord.entry i).book)
    · rw [h.comm_zero t hj hjx hj hd]
      exact IntervalAverage.supportedOn_zero _
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hd
    have hcy : X.part.cellOf y = c := X.part.cellOf_eq (hcj hy1)
    have hcb : c ∈ (X.ord.entry i).book := by
      rw [← hcy]
      exact X.part.mem_phys.1 hy2
    have hsub : X.part.phys (X.atom j).book ⊆ X.part.phys (Weak.base X i) :=
      (hcj.trans (X.part.cell_subset_phys hcb)).trans hbb
    exact (WeakB.supp_comm hA hjx).mono (union_subset hAt (hsub.trans subset_union_left))

/-- **The residual of a selected record** acts on its base plus the sites off the zone after the pass. -/
theorem OutHyp.R_out (h : OutHyp P π (Z := Z) (Z' := Z')) {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    MFI.SupportedOn (X.part.phys (Weak.base X i) ∪ Z'ᶜ) (FC.R P X π lng i) := by
  have hbb : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (I1MSupp.book_sub_base' X i)
  have hmono : X.part.phys (X.ord.entry i).book ∪ Zᶜ ⊆ X.part.phys (Weak.base X i) ∪ Z'ᶜ :=
    union_subset_union hbb h.compl
  unfold FC.R
  split_ifs with hl
  · exact (h.z.ord i).mono hmono
  · refine IntervalAverage.SupportedOn.add' (((h.z.ord i).sub (h.gd i)).mono hmono) ?_
    unfold I1WPass.Aghat
    rw [I1MSupp.comm_sum_left]
    refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
    unfold I1WPass.Ahat
    rw [I1MSupp.comm_smul_left]
    refine WeakB.supp_smul _ ?_
    unfold State.D
    rw [I1MSupp.comm_sum_right]
    refine IntervalAverage.SupportedOn.sum' _ fun j _ => ?_
    exact h.commA_atom hi (mem_filter.1 ht).1 j

/-- Seeds of words. -/
theorem OutHyp.seed_out (h : OutHyp P π (Z := Z) (Z' := Z')) (s : FC.Seed P X π lng) :
    MFI.SupportedOn (X.part.phys (FC.sBook P X π lng s) ∪ Z'ᶜ) (FC.sOp P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hbb : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (I1MSupp.book_sub_base' X i)
  have hc := h.compl
  cases κ
  · exact (h.z.ord i).mono (union_subset_union subset_rfl hc)
  · exact (h.gd i).mono (union_subset_union subset_rfl hc)
  · exact ((h.z.ord i).sub (h.gd i)).mono (union_subset_union subset_rfl hc)
  · exact h.R_out (P1.short_sel P π lng hv.1)
  · exact (h.z.ord i).mono (union_subset_union hbb hc)

theorem OutHyp.Ahat_out (h : OutHyp P π (Z := Z) (Z' := Z')) (x : FC.AccIx P X π lng) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2) ∪ Z'ᶜ) (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  WeakB.supp_smul _ ((h.A _ _ (P1.acc_memF P π lng x).2).mono (union_subset_union subset_rfl h.compl))

/-- Words of the pass. -/
theorem OutHyp.word_out (h : OutHyp P π (Z := Z) (Z' := Z')) (w : FC.Word P X π lng) :
    MFI.SupportedOn (X.part.phys (FC.wBook P X π lng w) ∪ Z'ᶜ) (FC.wOp P X π lng w) :=
  WeakB.supp_smul _ (P1.nest_out P π lng h.Ahat_out w.1 w.2.1.2 _ _ (h.seed_out w.2.1.1))

/-- **C4, generic form**: the outer half of the zone invariant after the pass `FC.wstateZ`. -/
theorem zout_wstateZ (h : OutHyp P π (Z := Z) (Z' := Z')) : ZOut Z' (FC.wstateZ P X π lng) := by
  have hc := h.compl
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact (h.z.ord i.1).mono (union_subset_union subset_rfl hc)
    · exact h.word_out w.1
  · rintro ((q | i | w | w) | z)
    · exact (h.z.pend q).mono (union_subset_union subset_rfl hc)
    · exact h.R_out i.2
    · exact h.word_out w.1
    · exact WeakB.supp_smul _ (P1.nest_out P π lng h.Ahat_out w.1 w.2.1.2 _ _
        ((h.z.pend w.2.1.1).mono (union_subset_union subset_rfl hc)))
    · exact WeakB.supp_smul _ (P1.nest_out P π lng h.Ahat_out z.1 z.2.1.2 _ _ (h.R_out z.2.1.1.2.1))
  · rintro (j | ⟨i, hi⟩)
    · exact (h.z.atom j).mono (union_subset_union subset_rfl hc)
    · exact (h.gd i).mono (union_subset_union subset_rfl hc)

end C4

/-! ## C4 at the completed pass -/

section Pass
variable (par : I1FRun.Params) (W : WPar) {x : WSt L} {Z : Finset (Fin L)}

/-- **The hypotheses of `zout_pass`** beyond the zone bundle: register facts, the zone a union of cells,
consecutive bookings of records, interval bookings of positive atoms, the bare clause, tables inside one
cell. -/
structure PassMeta (Z : Finset (Fin L)) (x : WSt L) : Prop where
  reg : RegF x
  union : cellInt Z x.Y.st = Z
  bk : ∀ i, x.Y.st.part.IsBooking (x.Y.st.ord.entry i).book
  pos : I1MSupp.PosIval x.Y.st
  bare : ∀ j src, (x.Y.st.atom j).kind = .bare src →
    MFI.SupportedOn (bareSites src) (x.Y.st.atom j).op ∧ bareSites src ⊆ x.Y.st.part.phys (x.Y.st.atom j).book
  table : ∀ j, (x.Y.st.atom j).IsTable → ∃ c, x.Y.st.part.phys (x.Y.st.atom j).book ⊆ x.Y.st.part.cell c

/-- **C4**: under the zone bundle at a zone that is a union of cells, every item of the completed pass
acts on its nominal support plus the sites off `zonePassR W.P Z x.Y`. -/
theorem zout_pass (h : ZC Z x) (hm : PassMeta Z x) :
    ZOut (zonePassR W.P Z x.Y) (FC.wPassC par W x).st := by
  have hU : (cellInt Z x.Y.st)ᶜ = Zᶜ := by rw [hm.union]
  have hO : OutHyp W.P (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st) (Z := Z)
      (Z' := zonePassR W.P Z x.Y) := by
    refine ⟨h.s, h.dg, h.j5, fun i => ?_, fun i t ht => ?_, fun i t d hd hEC => A_comm par W.P i t hd hEC,
      hm.bk, hm.bare, hm.table, zonePassR_sub W.P Z x.Y, fun j hj => ?_, fun i hi hiZ z hz y hy => ?_⟩
    · have := gd_out par W.P h hm.reg i
      rwa [hU] at this
    · have := A_out par W.P h ht (hm.bk i) hm.pos
      rwa [hU] at this
    · rw [Finset.disjoint_left]
      intro y hy hy'
      have hy2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy').1).2
      exact hj ((Finset.subset_union_left).trans (hy2 j (Finset.mem_union_left _ hy)))
    · exact (Finset.mem_filter.1 hy).2 i hi hiZ z hz
  exact zout_wstateZ hO

end Pass

end QUZ
