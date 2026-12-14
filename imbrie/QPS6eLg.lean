import imbrie.QPS6eIvT2
import imbrie.QPS6eRunW
import imbrie.QULfRun
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QPFRowRing
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QURLLemG

/-! # QPS6eLg · Lemma G (`PassC.lg`) at the states of the filtered class run (roadmap S6e)

Truth check of the remaining risk of ghost route (e)(B). Log: `QP_S6ELG_log.md`.

**Where the replay identity (J9) is used by Lemma G: nowhere.** `QURLSupp.wPassC_eq_gpassF_wf` reads its
hypothesis `hX : PX.WellFormed …` only as `hX.j2.ord i` (the ordinary record `i` is supported on the physical
sites of its booking), fed to `QURLLemG.wPassC_eq_gpassF_local` as `hF`. The other Lemma G routes
(`QULocPass.lg_local`, `QULfLG.lg_dt`, `QULfRun.lg_of_stInv`) take no `WellFormed` at all. So
`QPS6eRun.replay_obstruction_single` does not obstruct Lemma G.

Contents:
1. **`lg_of_osup`** (Lemma G with the record supports in place of `WellFormed`: the weakest input `WellFormed`
   supplied), `lg_of_wfNR` (from `QPS6eRun.WellFormedNR`), `lg_of_wf'` (`QPLR.lg_of_wf` factors through it).
2. **Every input of Lemma G at a state reads no pending operator**: `stInv_setPend`, `splitAgree_setPend`,
   `allClos_setPend`, `wfNR_setPend_of_wf`; hence `lg_setPend` (Lemma G at a zero-filtered state from the
   invariants of the unfiltered one).
3. **The gates of the filtered run**: `gt_casesF` (a stored gate is `1` or the gate of an earlier birth read at
   the FILTERED pass state `zS`), `birthGate_zeroBad` (that gate equals the one at the unfiltered pass state
   unless the birth absorbs a zeroed record), `miss_of_genF`.
4. **`lg_runF`**: `PassC.lg` at every clock of the filtered run from `QULfRun.StInv` of its state, the cores of
   gate `≠ 1` off the box, and `AllClos`; **`lg_runF_gen`**: with the gate input stated at the filtered pass
   states (birth tests inside `Q`) and the margin; witnesses `lg_runF_id` (identity filter: the unfiltered class
   run, `wRunC`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP
open QLRun PX.FC I1OpRun I1WRun QUO2aRun QPFRowRing

namespace QPS6eLg

variable {L : ℕ}

/-! ## 1. Lemma G without the replay identity -/

/-- **Local Lemma G with the record supports in place of `WellFormed`** (`QPLR.lg_of_wf` minus `hX`; `hX` was
read only as `hX.j2.ord i`, i.e. this `hsup`). -/
theorem lg_of_osup {par : I1FRun.Params} {W : WPar} {Km : Finset (Fin L)} (x : WSt L)
    (hsup : ∀ i, MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hs : I1TCover.SplitAgree par x.Y x.F x.gt)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (S : x.Y.st.ord.idx → Finset (Fin L))
    (hS : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ S i)
    (hg : ∀ i, ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ S i).Nonempty → c.2 = 1)
    (hA : ∀ i (t : ShellIx x.Y.st.aIdx), ∀ y ∉ S i, ∀ z,
      Weak.A W.P { x.Y.st with plus := QURLSmear.flipAt y z } i t =
        Weak.A W.P { x.Y.st with plus := z } i t) :
    LocEq Km (wPassC par W x) (I1JPass.gpassF W.P x.Y) := by
  rw [QURLLemG.wPassC_eq_gpassF_local par W x hs hd S hg (fun i => (hsup i).mono (hS i)) hA]
  exact LocEq.refl Km _

/-- **Local Lemma G at a state satisfying every clause of `WellFormed` except the replay identity (J9).** -/
theorem lg_of_wfNR {par : I1FRun.Params} {W : WPar} {Km : Finset (Fin L)} (x : WSt L) {ω : Disorder}
    {o : ℤ} (hX : QPS6eRun.WellFormedNR W.P ω o x.Y.st) (hs : I1TCover.SplitAgree par x.Y x.F x.gt)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (S : x.Y.st.ord.idx → Finset (Fin L))
    (hS : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ S i)
    (hg : ∀ i, ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ S i).Nonempty → c.2 = 1)
    (hA : ∀ i (t : ShellIx x.Y.st.aIdx), ∀ y ∉ S i, ∀ z,
      Weak.A W.P { x.Y.st with plus := QURLSmear.flipAt y z } i t =
        Weak.A W.P { x.Y.st with plus := z } i t) :
    LocEq Km (wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  lg_of_osup x (fun i => (hX.j2.ord i).1) hs hd S hS hg hA

/-- `QPLR.lg_of_wf` factors through `lg_of_wfNR` (so nothing of `WellFormed` beyond `WellFormedNR`, indeed
beyond (J2) of the ordinary records, is consumed). -/
theorem lg_of_wf' {par : I1FRun.Params} {W : WPar} {Km : Finset (Fin L)} (x : WSt L) {ω : Disorder}
    {o : ℤ} (hX : PX.WellFormed W.P ω o x.Y.st) (hs : I1TCover.SplitAgree par x.Y x.F x.gt)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (S : x.Y.st.ord.idx → Finset (Fin L))
    (hS : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ S i)
    (hg : ∀ i, ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ S i).Nonempty → c.2 = 1)
    (hA : ∀ i (t : ShellIx x.Y.st.aIdx), ∀ y ∉ S i, ∀ z,
      Weak.A W.P { x.Y.st with plus := QURLSmear.flipAt y z } i t =
        Weak.A W.P { x.Y.st with plus := z } i t) :
    LocEq Km (wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  lg_of_wfNR x (QPS6eRun.WellFormedNR.of_wf hX) hs hd S hS hg hA

/-! ## 2. The inputs of Lemma G read no pending operator -/

section SetPend
variable (x : WSt L) (A : x.Y.st.pend.idx → Op L)

/-- The completed-run state with its pending operators replaced by `A` (register and gates kept). -/
abbrev xP : WSt L := ⟨setPend x.Y A, x.F, x.gt⟩

theorem stInv_setPend : QULfRun.StInv (xP x A) ↔ QULfRun.StInv x := by
  constructor
  · intro h
    exact ⟨h.res, h.FA, h.tabLoc, h.gcell, h.k3, h.disj, ⟨h.book.ord, h.book.anchor, h.book.pos⟩, h.osup⟩
  · intro h
    exact ⟨h.res, h.FA, h.tabLoc, h.gcell, h.k3, h.disj, ⟨h.book.ord, h.book.anchor, h.book.pos⟩, h.osup⟩

theorem splitAgree_setPend (par : I1FRun.Params) :
    I1TCover.SplitAgree par (xP x A).Y (xP x A).F (xP x A).gt ↔ I1TCover.SplitAgree par x.Y x.F x.gt :=
  Iff.rfl

theorem allClos_setPend (Km K : Finset (Fin L)) :
    QLShell.AllClos Km K (xP x A).Y ↔ QLShell.AllClos Km K x.Y := Iff.rfl

/-- **Lemma G at a pending-filtered state from the invariants of the unfiltered state.** -/
theorem lg_setPend (par : I1FRun.Params) (W : WPar) (h : QULfRun.StInv x) {Km K : Finset (Fin L)}
    (hKm : Km ⊆ K) (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, c.2 ≠ 1 → Disjoint c.1 K)
    (hcl : QLShell.AllClos Km K x.Y) :
    LocEq Km (wPassC par W (xP x A)) (I1JPass.gpassF W.P (xP x A).Y) :=
  QULfRun.lg_of_stInv par W ((stInv_setPend x A).2 h) hKm hmiss hcl

/-- **`WellFormedNR` at a skeleton zero-filtered state of a well-formed state** (non-vacuity of `lg_of_wfNR`
at filtered states: the filtered pass state `zS` satisfies it whenever the unfiltered one is well-formed). -/
theorem wfNR_setPend_of_wf {P : Params} {ω : Disorder} {o : ℤ} (Z : GState L) (B : Z.st.pend.idx → Op L)
    (hB : ∀ q, B q = 0 ∨ B q = (Z.st.pend.entry q).op) (h : PX.WellFormed P ω o Z.st) :
    QPS6eRun.WellFormedNR P ω o (setPend Z B).st :=
  QPS6eRun.wellFormedNR_setPend Z B hB (QPS6eRun.WellFormedNR.of_wf h)

end SetPend

/-! ## 3. The gates of the filtered run -/

section Gates
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

/-- **The stored gates of the filtered run** (port of `QULfGate.gt_cases`): at clock `k` the gate of `B` is
`1` (never set) or the gate of a birth of an earlier clock `k'` with quantum interval `B`, read at the
FILTERED pass state `zS k'` of that clock. -/
theorem gt_casesF : ∀ (k : ℕ) (B : PP.Iv),
    ((QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt B).1 = 1 ∨
      ∃ k' < k, ∃ q ∈ birthsAt H k', q.2.1 = B ∧
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt B =
          birthGate W ω o (QPS6eIv.zS par W D ω o Y0 F0 H fl k') q := by
  intro k
  induction k with
  | zero => intro B; left; rfl
  | succ k ih =>
    intro B
    have hgt : (QPS6eIv.runF par W D ω o Y0 F0 H fl (k + 1)).gt =
        setGates W ω o (QPS6eIv.zS par W D ω o Y0 F0 H fl k)
          (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt (birthsAt H k) := by
      rw [QPS6eIv.runF_succ]
    rw [hgt]
    by_cases hb : ∃ q ∈ birthsAt H k, q.2.1 = B
    · obtain ⟨q, hq, hqB, he⟩ := QULfGate.setGates_mem W ω o _ (birthsAt H k) _ B hb
      exact Or.inr ⟨k, Nat.lt_succ_self k, q, hq, hqB, he⟩
    · push Not at hb
      rw [I1WAgree.setGates_of_not_mem W ω o _ (birthsAt H k) _ B hb]
      rcases ih B with h | ⟨k', hk', q, hq, hqB, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨k', by omega, q, hq, hqB, he⟩

/-- **The cores of gate `≠ 1` of the filtered run miss `K`** if every birth of an earlier clock whose gate,
read at the filtered pass state, is `≠ 1` has its quantum interval off `K`. -/
theorem miss_of_genF (k : ℕ) (K : Finset (Fin L))
    (hb : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (birthGate W ω o (QPS6eIv.zS par W D ω o Y0 F0 H fl k') q).1 ≠ 1 → Disjoint (clip L q.2.1) K) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt, c.2 ≠ 1 → Disjoint c.1 K := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  rcases gt_casesF par W D ω o Y0 F0 H fl k Pc.iv with h | ⟨k', hk', q, hq, hqB, he⟩
  · exact absurd h hne
  · have h1 := hb k' hk' q hq (by rw [← he]; exact hne)
    rw [hqB] at h1
    exact h1

end Gates

section ZeroBad
variable (W : WPar) (ω : Disorder) (o : ℤ)

/-- **The gate of a birth at a `zeroBad`-filtered state** equals its gate at the unfiltered state unless the
birth absorbs (`AsgPend` to its waiting interval) a record that the filter zeroes. -/
theorem birthGate_zeroBad (bs : List Trip) (Z : GState L) (b : Trip)
    (hno : ∀ q, AsgPend W.P Z b.1 q → ¬ QPFRowPend.Bad W.P Z bs q) :
    birthGate W ω o (zeroBad W.P bs Z) b = birthGate W ω o Z b := by
  unfold zeroBad
  refine birthGate_setPend (Z := Z) W ω o _ b fun q hq => ?_
  simp [hno q hq]

/-- A birth `b ∈ bs` of the filtered list never absorbs a record that is bad *for `b` itself*
(`Bad` asks `¬ (live ∧ I_o ⊆ C_b)` at some `b' ∈ bs`; absorption asks `live ∧ I_o ⊆ C_b`). So with a single
tested birth, its own gate is untouched by the filter. -/
theorem birthGate_zeroBad_single (Z : GState L) (b : Trip) :
    birthGate W ω o (zeroBad W.P [b] Z) b = birthGate W ω o Z b := by
  refine birthGate_zeroBad W ω o [b] Z b fun q hq hbad => ?_
  obtain ⟨-, b', hb', -, hno⟩ := hbad
  rw [List.mem_singleton] at hb'
  subst hb'
  exact hno ⟨hq.2.1, hq.2.2⟩

end ZeroBad

/-! ## 4. `PassC.lg` along the filtered run -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

/-- **`PassC.lg` at clock `k` of the filtered run** from `QULfRun.StInv` of its state (no `WellFormed`, no
split agreement), the cores of gate `≠ 1` off `K`, and `AllClos Km K`. -/
theorem lg_runF (k : ℕ) {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (h : QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt, c.2 ≠ 1 → Disjoint c.1 K)
    (hcl : QLShell.AllClos Km K (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :
    LocEq Km (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
      (I1JPass.gpassF W.P (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :=
  QULfRun.lg_of_stInv par W h hKm hmiss hcl

/-- **`PassC.lg` at clock `k` of the filtered run, gate input at the births**: `StInv` of the state, every
birth of an earlier clock whose gate at the FILTERED pass state `zS k'` is `≠ 1` off `K`, `AllClos Km K`. -/
theorem lg_runF_gen (k : ℕ) {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (h : QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
    (hb : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (birthGate W ω o (QPS6eIv.zS par W D ω o Y0 F0 H fl k') q).1 ≠ 1 → Disjoint (clip L q.2.1) K)
    (hcl : QLShell.AllClos Km K (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :
    LocEq Km (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
      (I1JPass.gpassF W.P (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :=
  lg_runF par W D ω o Y0 F0 H fl k hKm h (miss_of_genF par W D ω o Y0 F0 H fl k K hb) hcl

/-- **The same at a `zeroBad` filter, gate input split by absorption**: a birth that absorbs no zeroed record
is asked its gate at the UNFILTERED pass state `wPassC (runF k')` (`birthGate_zeroBad`); a birth that absorbs a
zeroed record (`hz`) must be off `K` outright. -/
theorem lg_runF_zeroBad (bs : ℕ → List Trip) (k : ℕ) {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (h : QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k))
    (hb : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (∀ p, AsgPend W.P (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k'))
          q.1 p →
        ¬ QPFRowPend.Bad W.P
          (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k')) (bs k') p) →
      (birthGate W ω o (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k'))
        q).1 ≠ 1 → Disjoint (clip L q.2.1) K)
    (hz : ∀ k' < k, ∀ q ∈ birthsAt H k',
      (∃ p, AsgPend W.P (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k'))
          q.1 p ∧
        QPFRowPend.Bad W.P
          (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k')) (bs k') p) →
      Disjoint (clip L q.2.1) K)
    (hcl : QLShell.AllClos Km K (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k).Y) :
    LocEq Km (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k))
      (I1JPass.gpassF W.P (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k).Y) := by
  refine lg_runF_gen par W D ω o Y0 F0 H _ k hKm h (fun k' hk' q hq hne => ?_) hcl
  by_cases ha : ∃ p, AsgPend W.P (wPassC par W
      (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k')) q.1 p ∧
      QPFRowPend.Bad W.P
        (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k')) (bs k') p
  · exact hz k' hk' q hq ha
  · push Not at ha
    refine hb k' hk' q hq ha ?_
    have e := birthGate_zeroBad W ω o (bs k')
      (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H (fun j => zeroBad W.P (bs j)) k')) q ha
    rw [← e]
    exact hne

/-- **Witness (identity filter)**: `lg_runF` at the identity filter is `QULfRun.lg_of_stInv` at the unfiltered
completed run `wRunC` (the class run `frun` of route C): the filtered statement specialises to the unfiltered one. -/
theorem lg_runF_id (k : ℕ) {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (h : QULfRun.StInv (wRunC par W D ω o Y0 F0 H k))
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) (wRunC par W D ω o Y0 F0 H k).F
        (wRunC par W D ω o Y0 F0 H k).gt, c.2 ≠ 1 → Disjoint c.1 K)
    (hcl : QLShell.AllClos Km K (wRunC par W D ω o Y0 F0 H k).Y) :
    LocEq Km (wPassC par W (wRunC par W D ω o Y0 F0 H k))
      (I1JPass.gpassF W.P (wRunC par W D ω o Y0 F0 H k).Y) := by
  have e : QPS6eIv.runF par W D ω o Y0 F0 H (fun _ => id) k = wRunC par W D ω o Y0 F0 H k := by
    show wRunF par W _ _ ω o (fun _ => id) Y0 F0 H k = _
    rw [wRunF_id, wRunR_own]
  have := lg_runF par W D ω o Y0 F0 H (fun _ => id) k hKm (e ▸ h) (e ▸ hmiss) (e ▸ hcl)
  rw [e] at this
  exact this

end Run

/-! ## 5. The instance of `ClsStepF`'s `pass.lg` -/

section Cls
open QPRun QPT2Cat

/-- **`(C2F … k).pass.lg` in the exact form `QPS6eIv.ClsStepF` asks** (`CClockGF.pass.lg` at `R2F … fl k`, box
`Km k`), from `QULfRun.StInv` of the filtered class state, the births of gate `≠ 1` at the filtered pass states
off `K' k`, and `AllClos (Km k) (K' k)` (`K'` an intermediate gate box, `Km k ⊆ K' k`, as `QULfRun.lg_runT`'s
`Kg`). At `fl = QPS6eIv.flC …` this is the field of `ClsStepF`. -/
theorem lg_C2F (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (fl : ℕ → GState L → GState L) (Km K' : ℕ → Finset (Fin L)) (k : ℕ) (hKm : Km k ⊆ K' k)
    (h : QULfRun.StInv (QPS6eIv.R2F T F γ L ω' μ' H' fl k))
    (hb : ∀ k' < k, ∀ q ∈ birthsAt H' k',
      (birthGate (wpar T F γ ω') ω' 0 (QPS6eIv.Z2F T F γ L ω' μ' H' fl k') q).1 ≠ 1 →
        Disjoint (clip L q.2.1) (K' k))
    (hcl : QLShell.AllClos (Km k) (K' k) (QPS6eIv.R2F T F γ L ω' μ' H' fl k).Y) :
    LocEq (Km k) (wPassC T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' H' fl k))
      (I1JPass.gpassF (wpar T F γ ω').P (QPS6eIv.R2F T F γ L ω' μ' H' fl k).Y) :=
  lg_runF_gen T.fp (wpar T F γ ω') (F.D L) ω' 0 _ I1Geom.reg0 H' fl k hKm h hb hcl

end Cls

end QPS6eLg
