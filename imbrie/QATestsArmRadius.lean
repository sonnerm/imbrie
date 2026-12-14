import imbrie.QATestsArmDistance
import imbrie.QATestsArmProjection
import imbrie.QATestsInitialSpan

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


theorem local_pos_floor (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L) (u : QPT1Price.coords e → ℝ)
    (hs : s ≤ j) (hA : Schedule (F.Pr γ (QPRLT1.ofBox e u))) :
    let X := (QUGCbStmt.runLD F par' γ L e r D u s).Y.st
    ∀ i, (X.atom i).IsPos → (X.atom i).book.card ≤ 3 * (F.P γ).a (s+1) := by
  intro X
  cases s with
  | zero =>
    intro i hi
    have h := first_pos_width (P := F.Pr γ (QPRLT1.ofBox e u)) (n := F.n γ) (m := QPRLT1.maskL e r)
      (ν := QPRLT1.ofBox e u) (plus := F.plus L) hA i hi
    have he : (F.P γ).a 1 = 40 := by
      have h : (F.P γ).a = QPConstEx.aT := hA.2.2.1
      rw [h, QPConstEx.aT_one]
    exact h.trans (by rw [he]; decide)
  | succ s =>
    intro i hi
    obtain ⟨p,x,α,I,hk⟩ := hi
    have hh := (QUSur.runM_loc hL hw D u (s+1) (by omega)).roster.st.posJ3 i p x α I hk
    have hsize : (QPT1Def.WT F par' γ (QPRLT1.ofBox e u)).P.s = 3 := hL.sched.s
    rw [hsize] at hh
    refine hh.trans (Nat.mul_le_mul_left 3 ?_)
    rcases i with i | z
    · have hg := (QUSur.posGeo_loc hL hw D u (by omega : s ≤ j)).grade i.1 p x α I hk
      rw [Nat.add_comm 1] at hg
      exact hg.le
    cases hk

theorem distance_projected {P : PX.Params} {X : State L} {Y : Partition L}
    (hX : GF.RosterSt P X) (h : X.part.Refines Y)
    {k : X.ord.idx} {b : ShellIx X.aIdx}
    (hb : b ∈ Weak.shells X k) {a : ℕ}
    (hpos : ∀ i, (X.atom i).IsPos → (X.atom i).book.card ≤ 3*a) :
    ShellDistance (X.part.rebook Y (Weak.tBook X k b))
      (X.part.rebook Y (X.ord.entry k).book) (3*a) := by
  have hp {A : Finset (Fin X.part.n)} {z : Fin X.part.n} (hz : z ∈ A) :
      targetCell X.part Y z ∈ X.part.rebook Y A := by
    rw [target_rebook h]
    exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  intro y hy
  rw [target_rebook h] at hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_union.mp hv with hv | hv
  · exact ⟨_,hp hv,by omega,by omega⟩
  obtain ⟨j,hj,hvj⟩ := (I1MSupp.mem_foldr_union _ v b.conns).mp hv
  obtain ⟨hposj,z,hz⟩ := I1MSupp.conn_meets (hX.ordBk k) (PX.conns_mem hb hj)
  obtain ⟨hzj,hzk⟩ := Finset.mem_inter.mp hz
  have hc := (X.part.card_rebook_le h _).trans (hpos j hposj)
  have hiv := GF.PassAux.posIval P hX j hposj
  have hi := (X.part.rebook_isBooking (Q := Y) (B := (X.atom j).book) ⟨⟨v,hvj⟩,hiv⟩).2
  have h1 := across_ival hi (hp hvj) (hp hzj)
  have h2 := across_ival hi (hp hzj) (hp hvj)
  exact ⟨_,hp hzk,by omega,by omega⟩

end QATests
