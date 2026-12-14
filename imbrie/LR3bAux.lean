import imbrie.LRDefs

set_option autoImplicit false

noncomputable section

namespace PX.LR

open MBL ImbrieModel PX PX.PW
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- A sample whose hard mask is any given mask (transverse field `1` on `μ`, `0` elsewhere). -/
def omegaOfMask (μ : ℤ → Bool) : Disorder :=
  (fun _ => 0, (fun x => if μ x then 1 else 0, fun _ => 0))

theorem omegaOfMask_unit (μ : ℤ → Bool) : AJGood.UnitBox (omegaOfMask μ) := by
  refine ⟨fun z => ?_, fun x => ?_, fun x => ?_⟩
  · show |(if μ z then (1:ℝ) else 0)| ≤ 1
    split_ifs <;> simp
  · show |(0:ℝ)| ≤ 1
    simp
  · show |(0:ℝ)| ≤ 1
    simp

theorem mask_omegaOfMask (n : Numerics) (hpos : 0 < n.τ0) (hle : n.τ0 ≤ 1) (μ : ℤ → Bool) :
    SB.mask n (omegaOfMask μ) = μ := by
  funext x
  show decide (n.τ0 ≤ |transverse (omegaOfMask μ) x|) = μ x
  show decide (n.τ0 ≤ |(if μ x then (1:ℝ) else 0)|) = μ x
  cases h : μ x
  · simp [not_le.mpr hpos]
  · simpa using hle

private theorem via (P : Prop) (h : P) : P := h

/-- The metadata invariants do not read the sample. -/
theorem minv_omega_irrel {P : Params} {g : ℕ} {n : Numerics} {μ : ℤ → Bool} {ω ω' : Disorder} {o : ℤ}
    {plus : Config L} (h : MInv P g (FC.fstartY P n μ ω o L plus)) :
    MInv P g (FC.fstartY P n μ ω' o L plus) where
  gf p :=
    via (Set.Finite {i : I1YDefs.OrdIdxY (FC.sOutYm P μ o L) | (I1ZDefs.ordRT _ i.1).deg = p}) (h.gf p)
  book :=
    ⟨fun i => via ((Partition.single L).IsBooking (SB.buf (I1ZDefs.ordRT _ i.1).visit)) (h.book.ord i),
     fun i => via (I1ZDefs.rlo _ i.1.2 ∈ (Partition.single L).phys (SB.buf (I1ZDefs.ordRT _ i.1).visit)) (h.book.anchor i),
     fun j hj => via ((Partition.single L).IsBooking (I1YDefs.bookY _ j))
        (h.book.pos j (via (∃ p x α I0, I1YDefs.kindY _ j = .pos p x α I0) hj))⟩
  bb q := via (SB.buf (I1ZDefs.pendRT _ q.1).visit ⊆ SB.buf (I1ZDefs.pendRT _ q.1).visit) (h.bb q)
  p2 :=
    ⟨fun q => via
        (PKOutputs.IsInterval (SB.buf ((FC.sOrigsYm P μ o L).get q.1.1).seed.visit) ∧
        (SB.buf ((FC.sOrigsYm P μ o L).get q.1.1).seed.visit).Nonempty) (h.p2.ival q),
     fun q => via
        (SB.buf ((FC.sOrigsYm P μ o L).get q.1.1).seed.visit ⊆
        (Partition.single L).phys (SB.buf (I1ZDefs.pendRT _ q.1).visit)) (h.p2.sub q),
     fun q => via
        (I1ZDefs.rlo _ q.1.2.2 ∈ SB.buf ((FC.sOrigsYm P μ o L).get q.1.1).seed.visit) (h.p2.anchor q)⟩
  posCell j p x α I0 hk :=
    via (x ∈ I0 ∧ ∀ c ∈ I1YDefs.bookY _ j, ((Partition.single L).cell c ∩ I0).Nonempty)
      (h.posCell j p x α I0 (via (I1YDefs.kindY _ j = .pos p x α I0) hk))
  posIv j p x α I0 hk := h.posIv j p x α I0 (via (I1YDefs.kindY _ j = .pos p x α I0) hk)
  posLen j p x α I0 hk := h.posLen j p x α I0 (via (I1YDefs.kindY _ j = .pos p x α I0) hk)
  posGrade j p x α I0 hk := h.posGrade j p x α I0 (via (I1YDefs.kindY _ j = .pos p x α I0) hk)
  pendBk q := via ((Partition.single L).IsBooking (SB.buf (I1ZDefs.pendRT _ q.1).visit)) (h.pendBk q)
  pendGF p :=
    via (Set.Finite {q : I1YDefs.PendIdxY (FC.sOrigsYm P μ o L) | (I1ZDefs.pendRT _ q.1).deg = p}) (h.pendGF p)

/-- `MInv` of a state of clock `1` from the run invariant. -/
theorem minv_of_ginv {P : Params} {ω : Disorder} {o : ℤ} {Y : GState L} (h : GInv P ω o Y)
    (hk : Y.st.k = 1) : MInv P (P.a 1) Y where
  gf := h.gf
  book := (I1RPRun.nearInv_of_ginv h).book
  bb := (I1RPRun.nearInv_of_ginv h).bb
  p2 := h.pend.p2
  posCell := fun j p x α I0 hk' =>
    ⟨(h.wf.j2.pos j p x α I0 hk').2.2.2.1, (h.wf.j2.pos j p x α I0 hk').2.2.2.2⟩
  posIv := fun j p x α I0 hk' => h.hist.posIval j p x α I0 hk'
  posLen := fun j p x α I0 hk' => h.wf.j7 j p x α I0 hk'
  posGrade := fun j p x α I0 hk' => by
    have := h.wf.j4.pos j p x α I0 hk'
    rwa [hk] at this
  pendBk := fun q => (h.wf.j2.pend q).2.2.2
  pendGF := h.hist.pendGF

private theorem minv_strip {P : Params} {g : ℕ} {Y : GState L} (h : MInv P g Y) :
    MInv P g (I1OpStep.strip Y) :=
  { gf := h.gf
    book := ⟨h.book.ord, h.book.anchor, h.book.pos⟩
    bb := h.bb
    p2 := ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩
    posCell := h.posCell
    posIv := h.posIv
    posLen := h.posLen
    posGrade := h.posGrade
    pendBk := h.pendBk
    pendGF := h.pendGF }

theorem minv_fstartY_aux {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp P par n C θ0 β' K) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    MInv P (P.a 1) (FC.fstartY P n μ ω o L plus) := by
  set ω₀ := omegaOfMask μ with hω₀
  have hm : SB.mask n ω₀ = μ := mask_omegaOfMask n h.tau_pos h.tau_le μ
  have hY := FC.startY_inv_of (h.hypY (omegaOfMask_unit μ)) o L plus
  have hs : FC.fstartY P n μ ω₀ o L plus = I1OpStep.strip (I1YDefs.startY P n ω₀ o L par plus) := by
    rw [FC.strip_startY, hm]
  have hM : MInv P (P.a 1) (FC.fstartY P n μ ω₀ o L plus) := by
    rw [hs]
    exact minv_strip (minv_of_ginv hY.inv hY.clock)
  exact minv_omega_irrel hM

end PX.LR
