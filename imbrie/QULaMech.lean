import imbrie.QULaRoster
import imbrie.QPLRPrin
import imbrie.I1WRun
import imbrie.QPRLT1

/-! # QULaMech · the defect F0 of `QU_GSEP_log.md`, step by step, on the actual definitions
(worker QULa)

Round of 2026-12-07 19:00, item 3 (root locality). Log `QU_LA_log.md`.

F0 claims that `QPRLV2.GuardSep.asg` fails on the LOCAL run of a Type I row at some row witnesses.
Each step of the mechanism is a lemma here; none is wrong.

* **Step 1** (`GuardSep.asg` is asked at EVERY birth of the clock that meets `Λ`):
  `asgIn_of_cclock`, `asgIn_of_crunC`, and at a row witness `asgIn_of_t1Runs`: `QPLR.T1Runs` asks,
  on the local run (completed AND formal intermediate state), `AsgIn (clip S)` at every birth of
  every clock `k ≤ j` of `decH r.1` with `B` meeting `Λ`, whatever its guard (inside `Q` or not).
* **Step 2** (a positive atom at every hard site, kept by the passes): `QULaRoster.exists_posIx`
  (roster), `start_posAtom_book`/`_kind`; the completed pass and the formal pass keep every atom of
  the state and the partition (`wPassC_atom_inl`, `gpassF_atom_inl`, `wPassC_part`, `gpassF_part`);
  the local mask is hard at the collar site `lo e` (`maskL_lo`, Type II: `maskFn_lo`).
* **Step 3** (the witness's guard starts at `lo e` when the collar is soft): `witness_guard_lo`:
  at an `AdmC` history from the canonical start at a mask SOFT at `x`, every clock-0 record with
  `B.lo = x + 1` has `x ≤ S.lo`. Proof: (A2) through `GF.guard_of_admC` (the guard is `G5`'s
  `guardIv` on the state after the pass of clock 0, empty register), and every atom of that state
  booked at a site `≥ x + 1` is booked at sites `≥ x` only (`above_wPass0`: bare atoms; positive and
  promoted atoms have bookings `buf V` with `V` inside the hard sites, `QULaRoster.yRun_hard`).
* **Step 4** (the local atom at `lo e` breaks `AsgIn (clip S)`): `not_asgIn_of_atom` (generic),
  `not_asgIn_wPass0`, `not_asgIn_gpass0` (clock 0 of a completed / formal run from the canonical
  start at a mask hard at `x`: the atom at `x` is assigned to every `B` with `B.lo ≤ x + 1 ≤ B.hi`,
  and its support contains `x − 1`), `not_guardSep_wPass0`, `not_guardSep_gpass0`;
  `mem_decH_of_birth` (the clock-0 birth is in the local history `decH r.1`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULa

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FH PX.FC I1WRun
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Step 1: the hypotheses ask `asg` at every birth meeting `Λ` -/

section Step1

/-- **`CClock` asks `AsgIn (clip S)` at every birth of its clock meeting `Λ`**, on the completed AND on
the formal intermediate state (`step.gs.asg`, `step.gs'.asg`). -/
theorem asgIn_of_cclock {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hc : QPLR.CClock par W D ω o Y0 F0 H K Km k) {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k)
    (hB : (clip L c.2.1).Nonempty) :
    QPGLoc.AsgIn W.P (clip L c.2.2) (wPassC par W (wRunC par W D ω o Y0 F0 H k)) c.1 c.2.1 ∧
      QPGLoc.AsgIn W.P (clip L c.2.2) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) c.1 c.2.1 :=
  ⟨hc.step.gs.asg c hm hB, hc.step.gs'.asg c hm hB⟩

theorem asgIn_of_crunC {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {N k : ℕ}
    (h : QPLR.CRunC par W D ω o Y0 F0 H K Km N) (hk : k < N) {c : PP.Iv × PP.Iv × PP.Iv}
    (hm : c ∈ H.trips k) (hB : (clip L c.2.1).Nonempty) :
    QPGLoc.AsgIn W.P (clip L c.2.2) (wPassC par W (wRunC par W D ω o Y0 F0 H k)) c.1 c.2.1 ∧
      QPGLoc.AsgIn W.P (clip L c.2.2) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) c.1 c.2.1 :=
  asgIn_of_cclock (h.clock k hk) hm hB

open QPRLT1 in
/-- **Step 1 at a row witness**: `QPLR.T1Runs` asks, on the LOCAL run, `AsgIn (clip S)` at every birth
of every clock `k ≤ j` of the local history `decH r.1` whose `B` meets `Λ` (on the completed and on the
formal intermediate state), with no condition on where its guard lies. -/
theorem asgIn_of_t1Runs {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : QPLR.T1Runs F par' γ K Km)
    {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) {c : PP.Iv × PP.Iv × PP.Iv}
    (hm : c ∈ (decH r.1).trips k) (hB : (clip L c.2.1).Nonempty) :
    QPGLoc.AsgIn (F.Pr γ (QPLR.wL e ω)) (clip L c.2.2)
        (wPassC par' (QPT1Def.WT F par' γ (QPLR.wL e ω)) (wRunC par' (QPT1Def.WT F par' γ (QPLR.wL e ω))
          (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) k)) c.1 c.2.1 ∧
      QPGLoc.AsgIn (F.Pr γ (QPLR.wL e ω)) (clip L c.2.2)
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QPLR.fZ (QPT1Def.WT F par' γ (QPLR.wL e ω)) (F.D L)
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) k)) c.1 c.2.1 :=
  asgIn_of_crunC (h.l L e r ω H μ j hW) hk hm hB

end Step1

/-! ## 2. Step 2: the passes keep the atoms; the local masks are hard at the collar -/

section Step2

/-- **The completed pass keeps every atom** (`FC.wstate`: `atom (inl j) = X.atom j`). -/
theorem wPassC_atom_inl (par : I1FRun.Params) (W : WPar) (x : WSt L) (j : x.Y.st.aIdx) :
    (wPassC par W x).st.atom (Sum.inl j) = x.Y.st.atom j := rfl

theorem wPassC_part (par : I1FRun.Params) (W : WPar) (x : WSt L) :
    (wPassC par W x).st.part = x.Y.st.part := rfl

/-- **The formal pass keeps every atom** (`I1JPass.wstate`). -/
theorem gpassF_atom_inl (P : Params) (Y : GState L) (j : Y.st.aIdx) :
    (I1JPass.gpassF P Y).st.atom (Sum.inl j) = Y.st.atom j := rfl

theorem gpassF_part (P : Params) (Y : GState L) : (I1JPass.gpassF P Y).st.part = Y.st.part := rfl

open QPRLT1 in
/-- **The local mask of a Type I row is hard at the collar site `lo e`** (`lo e ∉ Q`). -/
theorem maskL_lo (e : CD.Key) (r : QPT1Price.RowKey) : maskL e r (CD.lo e) = true := by
  have hlo : CD.lo e ∉ QPT1Def.resBox e := by simp [QPT1Def.resBox]
  simp [maskL, hlo]

/-- **The mask of a Type II class is hard at the collar site `lo e`** (`lo e ∉ Qu e`). -/
theorem maskFn_lo (e : CD.Key) (c : QPT2Cat.T2Class) : QPT2Cat.maskFn (QPT2Cat.Qu e) c (CD.lo e) = true := by
  have hlo : CD.lo e ∉ QPT2Cat.Qu e := by simp [QPT2Cat.Qu]
  simp [QPT2Cat.maskFn, hlo]

end Step2

/-! ## 3. Step 4, generic: an assigned atom whose support leaves `clip S` -/

section Generic

theorem aset_of_pos {Z : GState L} {j : Z.st.aIdx} {p : ℕ} {a : Fin L} {α : ℝ} {I0 : Finset (Fin L)}
    (hk : (Z.st.atom j).kind = .pos p a α I0) :
    I1RLStep.aset Z j = Z.st.part.phys (Z.st.atom j).book := by
  unfold I1RLStep.aset
  rw [hk]
  rfl

/-- **An assigned positive atom with a support site off `clip S` breaks `AsgIn (clip S)`**: if the
sites of its booking meet `B` (so it is assigned to `B`, G5) and contain a site `y ∉ clip S`. -/
theorem not_asgIn_of_atom {P : Params} {Z : GState L} {C B S : PP.Iv} (j : Z.st.aIdx) {p : ℕ}
    {a : Fin L} {α : ℝ} {I0 : Finset (Fin L)} (hk : (Z.st.atom j).kind = .pos p a α I0)
    {T : Finset (Fin L)} (hph : Z.st.part.phys (Z.st.atom j).book = T)
    (hB : (T ∩ clip L B).Nonempty) {y : Fin L} (hy : y ∈ T) (hyS : y ∉ clip L S) :
    ¬ QPGLoc.AsgIn P (clip L S) Z C B := by
  intro h
  have ha : I1RLStep.aset Z j = T := (aset_of_pos hk).trans hph
  have hasg : AsgAtom Z B j := (I1RLStep.asgAtom_iff Z B j).2 (by rw [ha]; exact hB)
  exact hyS (h.atom j hasg (I1RLStep.aset_sub Z j (by rw [ha]; exact hy)))

/-- `GuardSep` fails as soon as `AsgIn (clip S)` fails at one birth meeting `Λ`. -/
theorem not_guardSep_of {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC}
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs) (hB : (clip L c.2.1).Nonempty)
    (h : ¬ QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1) : ¬ QPRLV2.GuardSep P Z bs x :=
  fun gs => h (gs.asg c hc hB)

/-- `x + 1 ∈ buf {x} ∩ clip B` when `B.lo ≤ x + 1 ≤ B.hi`. -/
theorem buf_inter_clip {x : Fin L} (hxL : x.val + 1 < L) {B : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) :
    ((buf (Ival.point (x.val : ℤ)) : Finset (Fin L)) ∩ clip L B).Nonempty := by
  refine ⟨⟨x.val + 1, hxL⟩, Finset.mem_inter.2 ⟨mem_buf_point ?_ ?_, ?_⟩⟩
  · show ((x.val + 1 : ℕ) : ℤ) + 1 ≥ (x.val : ℤ)
    omega
  · show ((x.val + 1 : ℕ) : ℤ) ≤ (x.val : ℤ) + 1
    omega
  · rw [mem_clip]
    show B.lo ≤ ((x.val + 1 : ℕ) : ℤ) ∧ ((x.val + 1 : ℕ) : ℤ) ≤ B.hi
    omega

/-- The site `x − 1`, as a site of `Λ`. -/
def predSite (x : Fin L) (hx : 1 ≤ x.val) : Fin L := ⟨x.val - 1, by omega⟩

theorem predSite_val (x : Fin L) (hx : 1 ≤ x.val) : ((predSite x hx).val : ℤ) = (x.val : ℤ) - 1 := by
  show ((x.val - 1 : ℕ) : ℤ) = (x.val : ℤ) - 1
  omega

theorem predSite_mem_buf (x : Fin L) (hx : 1 ≤ x.val) :
    predSite x hx ∈ (buf (Ival.point (x.val : ℤ)) : Finset (Fin L)) := by
  refine mem_buf_point ?_ ?_ <;> rw [predSite_val] <;> omega

theorem predSite_not_mem_clip {x : Fin L} (hx : 1 ≤ x.val) {S : PP.Iv} (hS : (x.val : ℤ) ≤ S.lo) :
    predSite x hx ∉ clip L S := by
  rw [mem_clip, predSite_val]
  omega

end Generic

/-! ## 4. Step 4 at clock 0 of a run from the canonical start at a mask hard at `x` -/

section Clock0
variable {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {o : ℤ}
  {plus : Config L}

/-- **Step 4, completed run**: at clock 0 of a completed run from the canonical start at a mask hard at
`x` (prefix depth `≥ 2`), `AsgIn (clip S)` fails at every `(C, B, S)` with `B.lo ≤ x + 1 ≤ B.hi` and
`x ≤ S.lo` (`1 ≤ x`, `x + 1 < L`): the positive atom at `x` (booking `buf {x}`) is assigned to `B` and
its support contains `x − 1 ∉ clip S`. -/
theorem not_asgIn_wPass0 (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (F0 : PP.Reg)
    (H : I1Hist.Hist) (P : Params) (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {C B S : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) (hS : (x.val : ℤ) ≤ S.lo) :
    ¬ QPGLoc.AsgIn P (clip L S)
      (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) C B := by
  obtain ⟨i, hi⟩ := exists_posIx (L := L) hK x hx
  obtain ⟨a, hk⟩ := start_posAtom_kind (n := n) (ω := ω0) (plus := plus) i hi
  have hb := start_posAtom_book (n := n) (ω := ω0) (plus := plus) i hi
  refine not_asgIn_of_atom (Z := wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0))
    (Sum.inl (Sum.inr i)) hk (T := buf (Ival.point (x.val : ℤ))) ?_ (buf_inter_clip hxL hB1 hB2)
    (predSite_mem_buf x hx1) (predSite_not_mem_clip hx1 hS)
  exact (phys_single (L := L) _).trans hb

/-- **Step 4, formal run**: the same at the formal intermediate state of clock 0 (`gpassF` of the
canonical start, `opRunF 0 = start`). -/
theorem not_asgIn_gpass0 (P : Params) (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {C B S : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) (hS : (x.val : ℤ) ≤ S.lo)
    (P' : Params) :
    ¬ QPGLoc.AsgIn P' (clip L S) (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus)) C B := by
  obtain ⟨i, hi⟩ := exists_posIx (L := L) hK x hx
  obtain ⟨a, hk⟩ := start_posAtom_kind (n := n) (ω := ω0) (plus := plus) i hi
  have hb := start_posAtom_book (n := n) (ω := ω0) (plus := plus) i hi
  refine not_asgIn_of_atom (Z := I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus))
    (Sum.inl (Sum.inr i)) hk (T := buf (Ival.point (x.val : ℤ))) ?_ (buf_inter_clip hxL hB1 hB2)
    (predSite_mem_buf x hx1) (predSite_not_mem_clip hx1 hS)
  exact (phys_single (L := L) _).trans hb

theorem clip_nonempty_of {x : Fin L} (hxL : x.val + 1 < L) {B : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) : (clip L B).Nonempty := by
  obtain ⟨z, hz⟩ := buf_inter_clip hxL hB1 hB2
  exact ⟨z, (Finset.mem_inter.1 hz).2⟩

/-- **`GuardSep` fails at clock 0 of the completed run** (any register after the step). -/
theorem not_guardSep_wPass0 (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder)
    (F0 : PP.Reg) (H : I1Hist.Hist) (P : Params) (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB1 : c.2.1.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ c.2.1.hi) (hS : (x.val : ℤ) ≤ c.2.2.lo)
    (xx : CC) :
    ¬ QPRLV2.GuardSep P (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) bs xx :=
  not_guardSep_of hc (clip_nonempty_of hxL hB1 hB2)
    (not_asgIn_wPass0 par W D ω F0 H P hK hx hx1 hxL hB1 hB2 hS)

/-- **`GuardSep` fails at clock 0 of the formal run.** -/
theorem not_guardSep_gpass0 (P : Params) (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB1 : c.2.1.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ c.2.1.hi) (hS : (x.val : ℤ) ≤ c.2.2.lo)
    (P' : Params) (xx : CC) :
    ¬ QPRLV2.GuardSep P' (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus)) bs xx :=
  not_guardSep_of hc (clip_nonempty_of hxL hB1 hB2)
    (not_asgIn_gpass0 P hK hx hx1 hxL hB1 hB2 hS P')

end Clock0

/-! ## 5. Step 3: the witness's guard starts at `x` when the mask is soft at `x` -/

section Step3

/-- **`T` does not reach below `x` from above**: as soon as one site of `T` is `≥ x + 1`, every site
of `T` is `≥ x`. -/
def Above (x : ℤ) (T : Finset (Fin L)) : Prop :=
  (∃ y ∈ T, x + 1 ≤ (y.val : ℤ)) → ∀ y ∈ T, x ≤ (y.val : ℤ)

/-- The singleton partition: the cells meeting `S` cover exactly `S` (as `QULeftMech`). -/
theorem phys_meeting_single (S : Finset (Fin L)) :
    (Partition.single L).phys ((Partition.single L).meeting S) = S := by
  ext x
  rw [Partition.mem_phys]
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
  have hc : (Partition.single L).cell ((Partition.single L).cellOf x) = {x} := by
    have h1 := (Partition.single L).mem_cellOf x
    rw [Partition.single_cell] at h1 ⊢
    have h2 : x = (Partition.single L).cellOf x := Finset.eq_of_mem_singleton h1
    exact congrArg (fun y : Fin L => ({y} : Finset (Fin L))) h2.symm
  rw [hc]
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    exact hy.1 ▸ hy.2
  · intro hx
    exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_singleton_self x, hx⟩⟩

/-- **Bare atoms** (one site, or a bond on two neighbouring sites) do not reach below `x` from above. -/
theorem above_bare (x : ℤ) (b : Fin L ⊕ Fin (L + 1)) : Above x (bareSites b) := by
  rintro ⟨y0, hy0, hxy⟩ y hy
  rcases b with i | k
  · simp only [bareSites, Finset.mem_singleton] at hy0 hy
    subst hy0
    subst hy
    exact by omega
  · rw [mem_bareSites_inr] at hy0 hy
    omega

/-- **A one-site buffer of a visit inside the hard sites does not reach below a soft site `x` from
above**: the visit cannot contain `x`, so if its buffer reaches `x + 1` the visit starts at `≥ x + 1`. -/
theorem above_buf {mask : ℤ → Bool} {o x : ℤ} (hx : mask (o + x) = false) {t : I1ZRoster.RT L}
    (ht : HardRT mask o t) : Above x (buf t.visit : Finset (Fin L)) := by
  rintro ⟨y0, hy0, hxy⟩ y hy
  rw [buf, Finset.mem_filter] at hy0 hy
  obtain ⟨-, h01, h02⟩ := hy0
  obtain ⟨-, h1, -⟩ := hy
  have hlo : x + 1 ≤ t.visit.lo := by
    by_contra hc
    have h3 := ht x (by omega) (by omega)
    rw [hx] at h3
    exact Bool.false_ne_true h3
  omega

/-- **Every atom of the state after the completed pass of clock 0**, from the canonical start at a mask
soft at `x`, does not reach below `x` from above: bare atoms, the start's positive atoms (bookings
`buf V`, `V` a diagonal visit), the promoted atoms (bookings of ordinary records, `buf V`). -/
theorem above_wPass0 (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) {o : ℤ}
    {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {plus : Config L}
    (F0 : PP.Reg) (H : I1Hist.Hist) {x : ℤ} (hx : μ (o + x) = false)
    (j : (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.aIdx) :
    Above x ((wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.part.phys
      ((wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.atom j).book) := by
  have hS := yRun_hard (mask := μ) (o := o) (L := L) (PX.SB.K P0) (PX.SB.K P0)
  rcases j with (b | i) | ⟨i, -⟩
  · show Above x ((Partition.single L).phys ((Partition.single L).meeting (bareSites b)))
    rw [phys_meeting_single]
    exact above_bare x b
  · show Above x ((Partition.single L).phys (buf (I1ZDefs.posRT (I1YDefs.yOut P0 μ o L) i.1).visit))
    rw [phys_single]
    exact above_buf hx (hS.1 _ (List.get_mem _ _))
  · show Above x ((Partition.single L).phys (buf (I1ZDefs.ordRT (I1YDefs.yOut P0 μ o L) i.1).visit))
    rw [phys_single]
    exact above_buf hx (ordFamR_hard hS i.1.1)

theorem aset_of_not_table {Z : GState L} {j : Z.st.aIdx} (h : ¬ (Z.st.atom j).IsTable) :
    I1RLStep.aset Z j = Z.st.part.phys (Z.st.atom j).book := by
  unfold I1RLStep.aset
  rcases hk : (Z.st.atom j).kind with src | ⟨p, a, α, I0⟩ | ⟨K, ρ⟩
  · rfl
  · rfl
  · exact absurd ⟨K, ρ, hk⟩ h

/-- **The bookings of the atoms assigned to `B` lie at sites `≥ x`** when `B.lo = x + 1` and no atom
reaches below `x` from above. -/
theorem asgSites_ge {Z : GState L} {B : PP.Iv} {x : ℤ} (hB : B.lo = x + 1)
    (hA : ∀ j, Above x (Z.st.part.phys (Z.st.atom j).book)) :
    ∀ y ∈ asgSites Z B, x ≤ (y.val : ℤ) := by
  intro y hy
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
  obtain ⟨hasg, hnt⟩ := (Finset.mem_filter.1 hj).2
  have h1 := (I1RLStep.asgAtom_iff Z B j).1 hasg
  rw [aset_of_not_table hnt] at h1
  obtain ⟨y0, hy0⟩ := h1
  obtain ⟨hy0b, hy0c⟩ := Finset.mem_inter.1 hy0
  rw [mem_clip] at hy0c
  exact hA j ⟨y0, hy0b, by omega⟩ y hyj

theorem ivOf_lo_ge {T : Finset (Fin L)} (hT : T.Nonempty) {x : ℤ} (h : ∀ y ∈ T, x ≤ (y.val : ℤ)) :
    x ≤ (ivOf T).lo := by
  unfold ivOf
  split_ifs
  exact h _ (Finset.min'_mem _ _)

/-- **The guard (G5) with no stored cell starts at `≥ x`** when `B` does and the assigned bookings do. -/
theorem guardIv_lo_ge {Z : GState L} {R : PP.Reg} (hR : R.cells = []) {B : PP.Iv} {x : ℤ}
    (hB : x ≤ B.lo) (hA : ∀ y ∈ asgSites Z B, x ≤ (y.val : ℤ)) : x ≤ (guardIv Z R B).lo := by
  unfold guardIv
  rw [hR]
  show x ≤ (hullS (PP.snap [] B) (asgSites Z B)).lo
  unfold hullS
  split_ifs with hne
  · exact le_min hB (ivOf_lo_ge hne hA)
  · exact hB

/-- **Step 3: the witness's guard of a clock-0 birth with `B.lo = x + 1` starts at `≥ x`** when the
mask of the witness is soft at `x`: at an `AdmC` history from the canonical start (empty register),
(A2) makes `S` the guard `guardIv` computed on the state after the completed pass of clock 0, and no
atom of that state is booked across the soft site `x` from above (`above_wPass0`). -/
theorem witness_guard_lo {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {plus : Config L}
    {H : I1Hist.Hist} (hA : GF.AdmC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) I1Geom.reg0 H)
    {x : ℤ} (hx : μ (o + x) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = x + 1) (hBΛ : (clip L β.B).Nonempty) : x ≤ β.S.lo := by
  have hmem : (β.C, β.B, β.S) ∈ I1OpRun.birthsAt H 0 := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hk, rfl⟩
  obtain ⟨m, hm⟩ := List.get_of_mem hmem
  let τ : I1OpStep.TIx L (I1OpRun.birthsAt H 0) := ⟨m, by rw [hm]; exact hBΛ⟩
  have hg := GF.guard_of_admC hA 0 τ
  have eS : I1VCompose.tS τ = β.S := by
    show ((I1OpRun.birthsAt H 0).get m).2.2 = β.S
    rw [hm]
  have eB : I1OpStep.tB τ = β.B := by
    show ((I1OpRun.birthsAt H 0).get m).2.1 = β.B
    rw [hm]
  rw [eS, eB] at hg
  rw [hg]
  exact guardIv_lo_ge rfl (by omega) (asgSites_ge hB (above_wPass0 par W D ω I1Geom.reg0 H hx))

end Step3

end QULa
