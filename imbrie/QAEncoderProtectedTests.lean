import imbrie.QALocalWindow
import imbrie.QALocalRun
import imbrie.QASelectedBox

/-! # A charge in a local window is always at a tested birth

At the terminal step only guards meeting a changed site are used. The
whole final guard then belongs to a cell of the principal booking, even
when the guard has been clipped by the end of the chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS PX.RP

namespace QAProtected

theorem box_inner {L d : ℕ} {S : PP.Iv} {Q : Finset ℤ} (hne : (clip L S).Nonempty)
    (h : clip L S ⊆ QULd.inner L Q d) : (boxOf 0 L S d).sites ⊆ Q := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨h1,h2⟩ := mem_clip.mp hz
  have hL := z.isLt
  intro y hy
  obtain ⟨ha,hb⟩ := (QFRlBox.mem_boxOf_iff (L := L) (J := S) (r := d) (by omega) (by omega) (by omega)).mp hy
  let u := max S.lo (min y S.hi)
  have hu : 0 ≤ u ∧ u ≤ (L : ℤ) - 1 := by unfold u; omega
  let a : Fin L := ⟨u.toNat,by omega⟩
  let b : Fin L := ⟨y.toNat,by omega⟩
  have heu : (a.val : ℤ) = u := Int.toNat_of_nonneg hu.1
  have hey : (b.val : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have hi : a ∈ clip L S := by
    apply mem_clip.mpr
    unfold u at heu
    omega
  rw [← hey]
  unfold u at heu
  exact QULd.mem_inner.mp (h hi) b (by omega) (by omega)

theorem full_cell {L : ℕ} (X : PX.Partition L) (c : Fin X.n)
    {U H V : Finset (Fin L)} (hU : U = X.cell c) (hh : (U ∩ H).Nonempty)
    (h : ∃ B, H ⊆ X.phys B ∧ X.phys B ⊆ V) : U ⊆ V := by
  obtain ⟨B,hB,hV⟩ := h
  subst U
  obtain ⟨z,hz⟩ := hh
  obtain ⟨hc,hz⟩ := Finset.mem_inter.mp hz
  have he := X.mem_phys.mp (hB hz)
  rw [X.cellOf_eq hc] at he
  exact (X.cell_subset_phys he).trans hV


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

local notation "V₀" => Local.windows Crec P L e
local notation "C₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "U₀" => Local.need C₀ J₀ V₀

omit [QRPC.Adm Crec] in
theorem terminal_room :
    QPGeoFz.padK F₀ γ k ≤ reach (F₀).bp ((F₀).P γ) (k+1+1) + 1 + 12 * ((F₀).P γ).a (k+1+1) := by
  rw [QRLE.reach_succ_aT F₀ γ rfl rfl rfl rfl]
  change 12145 * QPConstEx.aT (k+1) + (reach (F₀).bp ((F₀).P γ) (k+1) + 210 * QPConstEx.aT (k+1) + 3) ≤ _
  have := QPConstEx.aT_pos (k+1)
  omega

omit [QRPC.Adm Crec] in
theorem terminal_contact (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hR : Local.Region T₀ C₀ J₀ V₀)
    (he : k+1 = J₀)
    (hh : (clip L (I1VCompose.tS τ) ∩ C₀).Nonempty) :
    (B₀).sites ⊆ QPT1Def.resBox e := by
  have hm : (I1OpStep.tB τ).Sub (I1VCompose.tS τ) :=
    (hR.guard k he.le).BS _ (List.get_mem _ τ.1)
  apply box_inner (d := QPGeoFz.padK F₀ γ k) (τ.2.mono (clip_mono hm))
  apply full_cell ((T₀).rA (k+1)).Y.st.part
    (I1OpStep.sCell ((T₀).reg k) ((T₀).bs k) τ) (hR.cell k he.le τ).symm hh
  have hc := terminal_room (Crec := Crec) (P := P) (γ := γ) (k := k)
  rw [he] at hc ⊢
  let X := QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x) (fun _ _ => false) x J₀
  change ∃ B, C₀ ⊆ X.Y.st.part.phys B ∧ X.Y.st.part.phys B ⊆ _
  unfold X
  rw [QUO2aRun.runR_own]
  obtain ⟨i,hi,hb⟩ := Local.changed_book hr hx
  exact ⟨_,hb,fun _ hz => QULd.prin_book_inner hi hc hz⟩

omit [QRPC.Adm Crec] in
theorem early_contact {Q : PP.Iv} (hr : Register H₀ Q) (hj : k+1 < J₀)
    (hh : (clip L (I1VCompose.tS τ) ∩ V₀ (k+1)).Nonempty) :
    (B₀).sites ⊆ QPT1Def.resBox e := by
  rw [Local.window_step hj] at hh
  obtain ⟨z,hz⟩ := hh
  obtain ⟨hz,hv⟩ := Finset.mem_inter.mp hz
  have hr' : QPGeoFz.padK F₀ γ k + 216 * QPConstEx.aT (k+1) ≤ QULq.gdB (k+1) := by
    have h := QULq.gd_le_gdB P QUConst.qStar γ k
    rw [show (QXFinal3.F3 P QUConst.qStar).par = QPConstEx.parT from rfl, QULd.gk_parT] at h
    exact h
  have hz' : z ∈ QULd.inner L (QPT1Def.resBox e) (QPGeoFz.padK F₀ γ k + 216 * QPConstEx.aT (k+1)) := by
    apply QULd.inner_anti (hr'.trans (le_trans
      (le_max_right (QULk.dK 0 (QULd.pF 833) (QUGSep.gk (F₀).par) QULq.gdB (k+1)) _)
      (Nat.le_add_right _ (QULd.pF 833 (k+1)))))
    exact hv
  have hw := guard_width hr τ
  rw [QPPiv9b.len_eq] at hw
  refine QULfGate.box_sub (r := QPGeoFz.padK F₀ γ k) hz fun y hy hy' h => ?_
  let u : Fin L := ⟨y.toNat,by omega⟩
  have he : (u.val : ℤ) = y := Int.toNat_of_nonneg hy
  rw [abs_le] at h
  rw [← he]
  exact QULd.mem_inner.mp hz' u (by omega) (by omega)

theorem tested_contact (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hR : Local.Region T₀ C₀ J₀ V₀)
    (hj : k < J₀) (hh : (clip L (I1VCompose.tS τ) ∩ U₀ k).Nonempty) :
    QUO2a.Tst F₀ γ L e r.1 (k,(I1OpRun.birthsAt H₀ k).get τ.1) := by
  refine ⟨List.get_mem _ _,hj,?_⟩
  unfold Local.need at hh
  split at hh
  · exact terminal_contact (τ := τ) hr hx hR (by assumption) hh
  · exact early_contact (τ := τ) (register hγ hr) (by omega) hh

end QAProtected
