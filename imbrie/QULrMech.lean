import imbrie.QULrFin
import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QXFinal3

/-! # QULrMech · why the PENDING half of QULh's reach is false: the pass creates pending words of every length

Worker QULr, round of 2026-12-07 (after UPDATE 22:25); log `QU_LR_log.md`, finding R1.

The weak pass `I1JPass.cpass P Y lng` (`gpassF = cpass … IsLongF`) puts into the pending ledger, for every
selected record `i₀` and every word on it, i.e. every `m ≥ 1` and every sequence `w : Fin m → AccIx` of
accepted shells retained by the bracket rule from the base `B(i₀)` (`RetK`), ONE pending record: an `R`-word
(`R_{i₀} ≠ 0`; seed kind `res` for a short, `long` for a refused `i₀`) or a `Z`-word (`R_{i₀} = 0`). Its base
(= booking = extent) is `B(i₀) ∪ ⋃_t Σ_t` (the bookings of all its shells), whatever its grade. So the extent
of the post-pass pending records is not bounded by any function of the clock: a chain of overlapping accepted
shells of length `m` gives a pending record spanning the whole chain.

* `cpass_part`, `base_zword`, `base_rword` (the extents of the two kinds of words, by `rfl`);
* **`exists_pend_chain`** (the pending word of a retained chain, and its support);
* **`not_reach_of_chain`**: QULh's `Reach V A` fails on the post-pass state as soon as the base of `i₀`
  meets `V` and one shell of a retained chain leaves `A` (any `V`, `A`: no margin helps);
* at the field: **`not_reachAt_of_chain`** (QUFinP's `ReachAt`, any families), **`not_reachR_of_chain`**
  (QUFinP's `ReachR` at any families, given the premises of `LocRestR` at one witness and clock);
* the field is asked everywhere: **`reachAt_of_PB`** (the other fields of `RemainingNowPB` give the premises
  of `LocRestR` at every witness and clock, through `QULrFin`'s route, which does not read `reach`),
  `not_remainingNowPB_of_noReach`, **`not_remainingNowPB_of_chain`**;
* the hypothesis in the terms of the state: `tBook_base`, `book_sub_base`, `base_mem_shells`, `mem_accSet`,
  `coverW`, `tBook_coverW`, **`exists_pend_cover`** (a chain of SHORT selected records with accepted base
  shells and consecutively overlapping bookings is one pending record), `not_reach_of_cover`,
  **`not_remainingNowPB_of_cover`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULr

open MBL ImbrieModel PX I1RLDefs I1JPass

variable {L : ℕ}

section Mech
variable (P : Params) (Y : PW.GState L) (lng : Y.st.ord.idx → Prop)

/-- The pass does not change the partition. -/
theorem cpass_part : (cpass P Y lng).st.part = Y.st.part := rfl

/-- **The extent of a `Z`-word**: the base of its seed and the bookings of its shells. -/
theorem base_zword (z : ZWord P Y.st lng) :
    ((cpass P Y lng).st.pend.entry (Sum.inr z)).base =
      Weak.base Y.st z.2.1.1.1 ∪
        Finset.univ.biUnion fun i => Weak.tBook Y.st (z.2.1.2 i).1.1 (z.2.1.2 i).1.2 :=
  rfl

/-- **The extent of an `R`-word**: the booking of its seed (the base, for the seeds `res`, `long`) and the
bookings of its shells. -/
theorem base_rword (w : RWord P Y.st lng) :
    ((cpass P Y lng).st.pend.entry (Sum.inl (Sum.inr (Sum.inr (Sum.inl w))))).base =
      sBook P Y.st lng w.1.2.1.1 ∪
        Finset.univ.biUnion fun i => Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2 :=
  rfl

/-- **Every retained chain of accepted shells on a selected record is a pending record of the pass**, whose
support contains the base of the seed and the bookings of all the shells (an `R`-word or a `Z`-word). -/
theorem exists_pend_chain {i0 : Y.st.ord.idx} (hi0 : i0 ∈ Weak.sel P Y.st) {m : ℕ} (hm : 1 ≤ m)
    (w : Fin m → AccIx P Y.st lng) (hret : RetK P Y.st lng (Weak.base Y.st i0) w) :
    ∃ q : (cpass P Y lng).st.pend.idx,
      Y.st.part.phys (Weak.base Y.st i0) ⊆ pSupp (cpass P Y lng) q ∧
        ∀ t, Y.st.part.phys (Weak.tBook Y.st (w t).1.1 (w t).1.2) ⊆ pSupp (cpass P Y lng) q := by
  have hU : ∀ t, Weak.tBook Y.st (w t).1.1 (w t).1.2 ⊆
      Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2 := fun t =>
    Finset.subset_biUnion_of_mem (fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) (Finset.mem_univ t)
  have fin : ∀ q : (cpass P Y lng).st.pend.idx,
      Weak.base Y.st i0 ∪ (Finset.univ.biUnion fun i => Weak.tBook Y.st (w i).1.1 (w i).1.2) ⊆
        ((cpass P Y lng).st.pend.entry q).base →
      Y.st.part.phys (Weak.base Y.st i0) ⊆ pSupp (cpass P Y lng) q ∧
        ∀ t, Y.st.part.phys (Weak.tBook Y.st (w t).1.1 (w t).1.2) ⊆ pSupp (cpass P Y lng) q := by
    intro q hq
    exact ⟨(Y.st.part.phys_mono (Finset.subset_union_left.trans hq)).trans
        (base_sub_pSupp (cpass P Y lng) q),
      fun t => (Y.st.part.phys_mono (((hU t).trans Finset.subset_union_right).trans hq)).trans
        (base_sub_pSupp (cpass P Y lng) q)⟩
  by_cases hR : I1JPass.R P Y.st lng i0 = 0
  · -- a `Z`-word
    exact ⟨_, fin (Sum.inr ⟨m, ⟨(⟨i0, hi0, hR⟩, w), hm, hret⟩⟩)
      (Finset.subset_of_eq (base_zword P Y lng ⟨m, ⟨(⟨i0, hi0, hR⟩, w), hm, hret⟩⟩).symm)⟩
  · have hs : i0 ∈ seeds P Y.st lng := Finset.mem_filter.2 ⟨hi0, hR⟩
    by_cases hl : lng i0
    · -- an `R`-word with seed `long`
      have hv : ValidSeed P Y.st lng (i0, Weak.SeedKind.long) := by
        show i0 ∈ long P Y.st lng ∧ i0 ∈ seeds P Y.st lng
        exact ⟨Finset.mem_filter.2 ⟨hi0, hl⟩, hs⟩
      exact ⟨_, fin (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨⟨m, ⟨(⟨(i0, Weak.SeedKind.long), hv⟩, w), hm, hret⟩⟩,
          fun h => Bool.false_ne_true h⟩))))
        (Finset.subset_of_eq (base_rword P Y lng ⟨⟨m, ⟨(⟨(i0, Weak.SeedKind.long), hv⟩, w), hm, hret⟩⟩,
          fun h => Bool.false_ne_true h⟩).symm)⟩
    · -- an `R`-word with seed `res`
      have hv : ValidSeed P Y.st lng (i0, Weak.SeedKind.res) := by
        show i0 ∈ short P Y.st lng ∧ i0 ∈ seeds P Y.st lng
        exact ⟨Finset.mem_filter.2 ⟨hi0, hl⟩, hs⟩
      exact ⟨_, fin (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨⟨m, ⟨(⟨(i0, Weak.SeedKind.res), hv⟩, w), hm, hret⟩⟩,
          fun h => Bool.false_ne_true h⟩))))
        (Finset.subset_of_eq (base_rword P Y lng ⟨⟨m, ⟨(⟨(i0, Weak.SeedKind.res), hv⟩, w), hm, hret⟩⟩,
          fun h => Bool.false_ne_true h⟩).symm)⟩

/-- **QULh's reach fails on the post-pass state at ANY pair of boxes `V`, `A`** as soon as a retained chain of
accepted shells on a selected record starts in `V` (a site of the seed's base in `V`) and leaves `A` (a site
of one of its shells outside `A`). -/
theorem not_reach_of_chain {V A : Finset (Fin L)} {i0 : Y.st.ord.idx} (hi0 : i0 ∈ Weak.sel P Y.st) {m : ℕ}
    (hm : 1 ≤ m) (w : Fin m → AccIx P Y.st lng) (hret : RetK P Y.st lng (Weak.base Y.st i0) w)
    {x : Fin L} (hx : x ∈ Y.st.part.phys (Weak.base Y.st i0)) (hxV : x ∈ V) {t : Fin m} {y : Fin L}
    (hy : y ∈ Y.st.part.phys (Weak.tBook Y.st (w t).1.1 (w t).1.2)) (hyA : y ∉ A) :
    ¬ QULh.Reach V A (cpass P Y lng) := by
  intro hR
  obtain ⟨q, h1, h2⟩ := exists_pend_chain P Y lng hi0 hm w hret
  exact hyA (hR.pend q ⟨x, Finset.mem_inter.2 ⟨h1 hx, hxV⟩⟩ (h2 t hy))

end Mech

/-! ## At the field `reach` of the assembly -/

section Field
open QPT1Def QPT1Price QPRLT1 QPRun

/-- **QUFinP's `ReachAt` fails at a clock where the local formal state has a retained chain of accepted shells
from `Km k` to the outside of `A k`** (any families). -/
theorem not_reachAt_of_chain {F : RuleFam} {γ : ℝ} {Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {j k : ℕ}
    {i0 : (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
      (decH r.1) k).st.ord.idx}
    (hi0 : i0 ∈ Weak.sel (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st) {m : ℕ} (hm : 1 ≤ m)
    (w : Fin m → AccIx (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st
      (IsLongF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st))
    (hret : RetK (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st
      (IsLongF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st)
      (Weak.base (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
        (F.plus L) (decH r.1) k).st i0) w)
    {x : Fin L} (hx : x ∈ (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
      (F.plus L) (decH r.1) k).st.part.phys
      (Weak.base (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
        (F.plus L) (decH r.1) k).st i0))
    (hxV : x ∈ Km L e j k) {t : Fin m} {y : Fin L}
    (hy : y ∈ (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
      (F.plus L) (decH r.1) k).st.part.phys
      (Weak.tBook (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0
        (F.plus L) (decH r.1) k).st (w t).1.1 (w t).1.2))
    (hyA : y ∉ A L e j k) :
    ¬ QUFinP.ReachAt F γ Km A L e r ω j k :=
  not_reach_of_chain (F.Pr γ (QPLR.wL e ω))
    (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
      (decH r.1) k)
    (IsLongF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k).st) hi0 hm w hret hx hxV hy hyA

/-- **QUFinP's field `ReachR` (at ANY families) is refuted by one row witness on positive volume, one clock
`k ≤ j` at which the premises of `LocRestR` hold, and a failure of `ReachAt` there** (e.g. by
`not_reachAt_of_chain`). -/
theorem not_reachR_of_chain {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (hL0 : 0 < L) (hk : k < j + 1)
    (hw : ∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k')
    (hlc : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k')
    (hpass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))
    (hiv : ∀ k' ≤ k, QLRun.LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k'))
    (hmid : ∀ k' ≤ k, QLRun.LocEq (Km L e j k')
      (gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k')))
    (hno : ¬ QUFinP.ReachAt F γ Km A L e r ω j k) :
    ¬ QUFinP.ReachR F par' γ K Km A :=
  fun h => hno (h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid)

end Field


/-! ## The field `reach` is asked at every clock of every witness (`RemainingNowPB` and R1) -/

section NoSec
open QPRun QPT1Def QPT1Price QPRLT1 QXFinal3


section No
variable {P : DisorderLaw} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j k : ℕ}

/-- **`RemainingNowPB P` gives QUFinP's `ReachAt` at every clock `k ≤ j` of every row witness on positive
volume** (its operator clauses give the premises of `LocRestR` through `QULrFin`'s route, which does not read
the field `reach`). -/
theorem reachAt_of_PB (h : QUFinP.RemainingNowPB P) (hγ : (F3 P QUConst.qStar).InRange γ)
    (hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL0 : 0 < L) (hk : k < j + 1) :
    QUFinP.ReachAt (F3 P QUConst.qStar) γ (QUFinP.KmB P QUConst.qStar 4000 0)
      (QUFinP.KgB P QUConst.qStar 4000 0) L e r ω j k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hR := t1ResBA_of_opIn hγ (h.opIn γ hγ) (h.opInF γ hγ)
  have hT := t1RunsKLp_BA (P := P) (q := QUConst.qStar) hγ (by norm_num) (by norm_num) (by norm_num)
    hR.supp (postPassRA_of_out hγ (by norm_num) hR.out)
  exact h.reach γ hγ L e r ω H μ j hW hL0 k hk
    (QULk.w_F3g P QUConst.qStar (by norm_num) hL 0 (QULq.gd_le_gdB P QUConst.qStar γ) L e r ω H μ j hW)
    (fun k' hk' => hT.l L e r ω H μ j hW hL0 k' (by omega))
    (hT.l L e r ω H μ j hW hL0 k hk).pass
    (fun k' hk' => hT.iv L e r ω H μ j hW hL0 k' (by omega))
    (fun k' hk' => hT.mid L e r ω H μ j hW hL0 k' (by omega))

/-- **One row witness on positive volume and one clock at which QUFinP's `ReachAt` fails make
`RemainingNowPB P` unsatisfiable.** -/
theorem not_remainingNowPB_of_noReach (hγ : (F3 P QUConst.qStar).InRange γ)
    (hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL0 : 0 < L) (hk : k < j + 1)
    (hno : ¬ QUFinP.ReachAt (F3 P QUConst.qStar) γ (QUFinP.KmB P QUConst.qStar 4000 0)
      (QUFinP.KgB P QUConst.qStar 4000 0) L e r ω j k) :
    ¬ QUFinP.RemainingNowPB P :=
  fun h => hno (reachAt_of_PB h hγ hW hL0 hk)

/-- **`RemainingNowPB P` is unsatisfiable as soon as ONE row witness on positive volume has, at one clock
`k ≤ j`, a retained chain of accepted shells on a selected record of the local formal state whose seed's base
meets `Km k` and one of whose shells leaves `Kg k`** (gate depth `gdB`, `c_p = 4000`, `r0 = 0`). -/
theorem not_remainingNowPB_of_chain (hγ : (F3 P QUConst.qStar).InRange γ)
    (hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL0 : 0 < L) (hk : k < j + 1)
    {i0 : (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.idx}
    (hi0 : i0 ∈ Weak.sel ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k).st)
    {m : ℕ} (hm : 1 ≤ m)
    (w : Fin m → I1JPass.AccIx ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k).st
      (I1JPass.IsLongF ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
        (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
          (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3 P QUConst.qStar).plus L) (decH r.1) k).st))
    (hret : I1JPass.RetK ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k).st
      (I1JPass.IsLongF ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
        (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
          (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3 P QUConst.qStar).plus L) (decH r.1) k).st)
      (Weak.base (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
        (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
        ((F3 P QUConst.qStar).plus L) (decH r.1) k).st i0) w)
    {x : Fin L}
    (hx : x ∈ (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.part.phys
      (Weak.base (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
        (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
        ((F3 P QUConst.qStar).plus L) (decH r.1) k).st i0))
    (hxV : x ∈ QUFinP.KmB P QUConst.qStar 4000 0 L e j k) {t : Fin m} {y : Fin L}
    (hy : y ∈ (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.part.phys
      (Weak.tBook (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
        (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
        ((F3 P QUConst.qStar).plus L) (decH r.1) k).st (w t).1.1 (w t).1.2))
    (hyA : y ∉ QUFinP.KgB P QUConst.qStar 4000 0 L e j k) :
    ¬ QUFinP.RemainingNowPB P :=
  not_remainingNowPB_of_noReach hγ hW hL0 hk (not_reachAt_of_chain hi0 hm w hret hx hxV hy hyA)

end No

end NoSec

/-! ## R1 in terms of the state: a chain of overlapping short selected records -/


section Cover

/-- The base shell's booking is the principal's booking. -/
theorem tBook_base (X : State L) (i : X.ord.idx) :
    Weak.tBook X i ShellIx.base = (X.ord.entry i).book := by
  simp [Weak.tBook, ShellIx.conns]

/-- The booking of a record lies in its base (two layers). -/
theorem book_sub_base (X : State L) (i : X.ord.idx) : (X.ord.entry i).book ⊆ Weak.base X i :=
  (Finset.subset_union_left : (X.ord.entry i).book ⊆ Weak.layer X (X.ord.entry i).book).trans
    Finset.subset_union_left

/-- The base shell is admissible for every principal. -/
theorem base_mem_shells (X : State L) (i : X.ord.idx) : ShellIx.base ∈ Weak.shells X i := by
  unfold Weak.shells ShellIx.admissible
  simp

/-- **The base shell of a short record that passes the length screen is an accepted shell of the pass.** -/
theorem mem_accSet {P : Params} {X : State L} {lng : X.ord.idx → Prop} {i : X.ord.idx}
    (hi : i ∈ short P X lng) (ha : Weak.Accepted P X i ShellIx.base) :
    (i, ShellIx.base) ∈ accSet P X lng := by
  unfold accSet
  refine Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨ShellIx.base, ?_, rfl⟩⟩
  exact Finset.mem_filter.2 ⟨base_mem_shells X i, ha⟩

/-- **The base shells of a chain of short records**, as accepted shells of the pass (`t ↦ i (t + 1)`). -/
def coverW {P : Params} {X : State L} {lng : X.ord.idx → Prop} {m : ℕ} (i : ℕ → X.ord.idx)
    (hsh : ∀ n ≤ m, i n ∈ short P X lng) (hacc : ∀ n ≤ m, Weak.Accepted P X (i n) ShellIx.base) :
    Fin m → AccIx P X lng :=
  fun t => ⟨(i (t.val + 1), ShellIx.base),
    mem_accSet (hsh _ (by have := t.isLt; omega)) (hacc _ (by have := t.isLt; omega))⟩

theorem tBook_coverW {P : Params} {X : State L} {lng : X.ord.idx → Prop} {m : ℕ} (i : ℕ → X.ord.idx)
    (hsh : ∀ n ≤ m, i n ∈ short P X lng) (hacc : ∀ n ≤ m, Weak.Accepted P X (i n) ShellIx.base)
    (t : Fin m) :
    Weak.tBook X (coverW i hsh hacc t).1.1 (coverW i hsh hacc t).1.2 = (X.ord.entry (i (t.val + 1))).book :=
  tBook_base X (i (t.val + 1))

variable (P : Params) (Y : PW.GState L) (lng : Y.st.ord.idx → Prop)

/-- **A chain of short selected records with accepted base shells and consecutively overlapping bookings gives
ONE pending record of the pass whose support contains all their bookings.** -/
theorem exists_pend_cover {m : ℕ} (hm : 1 ≤ m) (i : ℕ → Y.st.ord.idx)
    (hsh : ∀ n ≤ m, i n ∈ short P Y.st lng) (hacc : ∀ n ≤ m, Weak.Accepted P Y.st (i n) ShellIx.base)
    (hov : ∀ n < m, ((Y.st.ord.entry (i (n + 1))).book ∩ (Y.st.ord.entry (i n)).book).Nonempty) :
    ∃ q : (cpass P Y lng).st.pend.idx,
      ∀ n ≤ m, Y.st.part.phys (Y.st.ord.entry (i n)).book ⊆ pSupp (cpass P Y lng) q := by
  have hret : RetK P Y.st lng (Weak.base Y.st (i 0)) (coverW i hsh hacc) := by
    rintro ⟨t, ht⟩
    rw [tBook_coverW]
    rcases t with _ | t
    · obtain ⟨y, hy⟩ := hov 0 (by omega)
      rw [Finset.mem_inter] at hy
      exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_union_left _ (book_sub_base Y.st (i 0) hy.2)⟩⟩
    · obtain ⟨y, hy⟩ := hov (t + 1) (by omega)
      rw [Finset.mem_inter] at hy
      refine ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_union_right _ ?_⟩⟩
      refine Finset.mem_biUnion.2 ⟨⟨t, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · show t < t + 1
        omega
      · rw [tBook_coverW]
        exact hy.2
  have hi0 : i 0 ∈ Weak.sel P Y.st := (Finset.mem_filter.1 (hsh 0 (by omega))).1
  obtain ⟨q, h1, h2⟩ := exists_pend_chain P Y lng hi0 hm (coverW i hsh hacc) hret
  refine ⟨q, fun n hn => ?_⟩
  rcases n with _ | n
  · exact (Y.st.part.phys_mono (book_sub_base Y.st (i 0))).trans h1
  · have h := h2 ⟨n, by omega⟩
    rw [tBook_coverW] at h
    exact h

/-- **QULh's reach fails on the post-pass state at ANY `V`, `A`** when a chain of overlapping short selected
records with accepted base shells starts in `V` and leaves `A`. -/
theorem not_reach_of_cover {V A : Finset (Fin L)} {m : ℕ} (hm : 1 ≤ m) (i : ℕ → Y.st.ord.idx)
    (hsh : ∀ n ≤ m, i n ∈ short P Y.st lng) (hacc : ∀ n ≤ m, Weak.Accepted P Y.st (i n) ShellIx.base)
    (hov : ∀ n < m, ((Y.st.ord.entry (i (n + 1))).book ∩ (Y.st.ord.entry (i n)).book).Nonempty)
    {x : Fin L} (hx : x ∈ Y.st.part.phys (Y.st.ord.entry (i 0)).book) (hxV : x ∈ V) {n : ℕ} (hn : n ≤ m)
    {y : Fin L} (hy : y ∈ Y.st.part.phys (Y.st.ord.entry (i n)).book) (hyA : y ∉ A) :
    ¬ QULh.Reach V A (cpass P Y lng) := by
  intro hR
  obtain ⟨q, hq⟩ := exists_pend_cover P Y lng hm i hsh hacc hov
  exact hyA (hR.pend q ⟨x, Finset.mem_inter.2 ⟨hq 0 (by omega) hx, hxV⟩⟩ (hq n hn hy))

end Cover

/-! ## At the field `reach` of `RemainingNowPB` -/

section FieldCover
open QPT1Def QPT1Price QPRLT1 QPRun QXFinal3

/-- **`RemainingNowPB P` is unsatisfiable as soon as ONE row witness on positive volume has, at one clock
`k ≤ j`, a chain of short selected records of its local formal state (accepted base shells, consecutively
overlapping bookings) whose first booking meets `Km k` and one of whose bookings leaves `Kg k`** (gate depth
`gdB`, `c_p = 4000`, `r0 = 0`). -/
theorem not_remainingNowPB_of_cover {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hγ : (F3 P QUConst.qStar).InRange γ)
    (hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL0 : 0 < L) (hk : k < j + 1)
    {m : ℕ} (hm : 1 ≤ m)
    (i : ℕ → (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.idx)
    (hsh : ∀ n ≤ m, i n ∈ short ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k).st
      (IsLongF ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
        (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
          (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3 P QUConst.qStar).plus L) (decH r.1) k).st))
    (hacc : ∀ n ≤ m, Weak.Accepted ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k).st
      (i n) ShellIx.base)
    (hov : ∀ n < m, (((LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.entry (i (n + 1))).book ∩
      ((LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.entry (i n)).book).Nonempty)
    {x : Fin L}
    (hx : x ∈ (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.part.phys
      ((LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.entry (i 0)).book)
    (hxV : x ∈ QUFinP.KmB P QUConst.qStar 4000 0 L e j k) {n : ℕ} (hn : n ≤ m) {y : Fin L}
    (hy : y ∈ (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.part.phys
      ((LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
      (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
      ((F3 P QUConst.qStar).plus L) (decH r.1) k).st.ord.entry (i n)).book)
    (hyA : y ∉ QUFinP.KgB P QUConst.qStar 4000 0 L e j k) :
    ¬ QUFinP.RemainingNowPB P :=
  not_remainingNowPB_of_noReach hγ hW hL0 hk
    (not_reach_of_cover ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
      (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L) (F3 P QUConst.qStar).par
        ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P QUConst.qStar).plus L) (decH r.1) k)
      (IsLongF ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω))
        (LR.fRun ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).D L)
          (F3 P QUConst.qStar).par ((F3 P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3 P QUConst.qStar).plus L) (decH r.1) k).st)
      hm i hsh hacc hov hx hxV hn hy hyA)

end FieldCover


end QULr
