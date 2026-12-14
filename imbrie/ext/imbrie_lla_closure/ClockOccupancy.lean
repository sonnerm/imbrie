import imbrie.ext.imbrie_lla_closure.ClockAnchorMass

/-! A clock count can be unbounded when the number of distinct required shell
labels at each clock is small. The concrete F3g schedule fits nineteen
labels per clock in the original budget of forty-three root grades. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP QPRun QPBXM QPT2Cat QPT2Code QPT2Cover QPBXT QPBXTC
  QPBXTCCls QPBXTCStop QPBXTCCertYC QRM7 QRL6 QXFinal3 QPClsWin QUY1Tree

namespace ImbrieClosure.ClockGapCover

private theorem grade_sum (j : ℕ) :
    19 * (∑ c ∈ Finset.Ico 2 j, QPConstEx.aT (c + 2)) ≤ 43 * QPConstEx.aT (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : 2 ≤ j
    · have a129 : 129 ≤ QPConstEx.aT (j+1) :=
        QPConstEx.aT_strictMono.monotone (show 3 ≤ j+1 by omega)
      have ratio : 43 * QPConstEx.aT (j+1) ≤ 24 * QPConstEx.aT (j+2) := by
        rw [QPConstEx.aT_succ_succ]
        omega
      rw [Finset.sum_Ico_succ_top hj, Nat.mul_add]
      change _ ≤ 43 * QPConstEx.aT (j+2)
      omega
    · have h : j ≤ 1 := by omega
      interval_cases j <;> decide

/-- Exact distinct shell labels required by `ThinAnchorR` on a particular
native term, with the row-existence and prebirth tests retained. -/
def requiredLabels {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    (Z : ZsO F γ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (τ : CLEx L) : Finset (SInfo L) :=
  let R := tagF (F := F) (γ := γ) ω τ
  (R.map Prod.fst).toFinset.filter fun σ =>
    rootInfo τ ≠ some σ ∧ ¬ Z L ω j i t τ σ ∧ ¬ psProj F γ L ω j i t τ σ ∧
    144 < σ.grade ∧ ∃ h ∈ rowsAt R σ, ThinRow (1/12) σ.grade h

/-- A per-term sufficient condition with no upper bound on either grade or
clock. Within each clock, identical required labels share a single charge. -/
theorem anchors_of_occupancy {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    {γ : ℝ} (range : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (cap : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (term : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    (occupancy : ∀ c ∈ Finset.Ico 2 j,
      ((requiredLabels (QRL6V2.zsQ₀ Crec P γ) i t τ).filter (fun σ => σ.clock = c)).card ≤ 19) :
    let F := F3g Crec P QUConst.qStar
    let O := repF F γ L ω j i
    let ρ := rootCell (St F γ ω L j)
    ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, (a.2 : ℝ)) ≤ 43 * grade F γ ω L j i ∧
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
        ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1 → ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
        (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1/12) x.1.grade h) →
        ∃ a ∈ A, ProjHull ρ O x.1 a.1 ∧ x.1.grade ≤ a.2 := by
  let F := F3g Crec P QUConst.qStar
  let R := tagF (F := F) (γ := γ) ω τ
  let H := requiredLabels (QRL6V2.zsQ₀ Crec P γ) i t τ
  let hull := ProjHull (L := L) (rootCell (St F γ ω L j)) (repF F γ L ω j i)
  have legal := QUDRFin.legal_F3g P QUConst.qStar range
  have valid : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp legal.valid
  have spec {σ : SInfo L} (hs : σ ∈ H) : σ.clock ∈ Finset.Ico 2 j ∧ σ.grade < QPConstEx.aT (σ.clock+2) ∧ ∃ u, hull σ u := by
    obtain ⟨tag, hr, hnz, _, hg, _⟩ := Finset.mem_filter.mp hs
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp tag)
    have hr' : rootInfo τ ≠ some x.1 := eq ▸ hr
    have up : σ.grade < QPConstEx.aT (σ.clock+2) := eq ▸
      (QRL6A.sow_of_tag legal cap.1 valid
       (QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω) term hx hr').2.1
    have lo : 2 ≤ σ.clock := by
      by_contra! low
      have small := QPConstEx.aT_strictMono.monotone (show σ.clock+2 ≤ 3 by omega)
      have val : QPConstEx.aT 3 = 129 := by decide
      omega
    have hmap : (tagPF F γ ω τ).map Prod.snd = R := QRL6F.pfTagP_map_snd _ _ τ []
    change x ∈ R at hx
    obtain ⟨e, he, ex⟩ := List.mem_map.mp (hmap ▸ hx)
    obtain ⟨q, _, occ⟩ := QRL6G.tagPF_shO term he (show rootInfo τ ≠ some e.2.1 from ex ▸ hr')
    have inv : QRL6D.Inv j (QPBXTC.texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
    have hi : e.2.1.clock < j := w7t_clock occ (inv.ord i)
    rw [ex, eq] at hi
    obtain ⟨A, _, anc⟩ := mass_anchors_at_clock P range cap term σ.clock
    obtain ⟨a, _, hit, _⟩ := anc x hx hr' (eq ▸ hnz) (eq ▸ hg) (eq ▸ rfl : x.1.clock = σ.clock)
    exact ⟨Finset.mem_Ico.mpr ⟨lo, hi⟩, up, a.1, eq ▸ hit⟩
  let point (σ : SInfo L) := if h : ∃ u, hull σ u then Classical.choose h else 0
  let weight (σ : SInfo L) := (point σ, σ.grade)
  have sum : (∑ σ ∈ H, σ.grade) ≤ 43 * QPConstEx.aT (j+1) := by
    calc
      (∑ σ ∈ H, σ.grade) = ∑ c ∈ Finset.Ico 2 j, ∑ σ ∈ H.filter (fun σ => σ.clock = c), σ.grade :=
        (Finset.sum_fiberwise_of_maps_to (fun σ hσ => (spec hσ).1) _).symm
      _ ≤ ∑ c ∈ Finset.Ico 2 j, 19 * QPConstEx.aT (c+2) := by
        apply Finset.sum_le_sum
        intro c hc
        refine (Finset.sum_le_sum (g := fun _ => QPConstEx.aT (c+2)) (fun σ hσ => ?_)).trans ?_
        · obtain ⟨h, eq⟩ := Finset.mem_filter.mp hσ
          exact eq ▸ (spec h).2.1.le
        · simpa using Nat.mul_le_mul_right (QPConstEx.aT (c+2)) (occupancy c hc)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact grade_sum j
  have clock : (St F γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ _
  have floor : QPConstEx.aT (j+1) ≤ grade F γ ω L j i := by
    have lower := (QPFacts.run_inv legal cap.1 L j).1.wf.j4.ord i
    change QPConstEx.aT (St F γ ω L j).k ≤ grade F γ ω L j i at lower
    rw [clock, Nat.add_comm] at lower
    exact lower
  refine ⟨H.image weight, ?_, ?_⟩
  · have cost : (∑ a ∈ H.image weight, a.2) ≤ ∑ σ ∈ H, σ.grade :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    exact_mod_cast cost.trans (sum.trans (Nat.mul_le_mul_left 43 floor))
  · intro x hx hr hnz late hg thin
    have h : x.1 ∈ H := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hx), hr, hnz, late, hg, thin⟩
    have p := (spec h).2.2
    exact ⟨weight x.1, Finset.mem_image_of_mem _ h, by simpa only [weight, point, p, ↓reduceDIte] using Classical.choose_spec p, le_rfl⟩

#print axioms anchors_of_occupancy
end ImbrieClosure.ClockGapCover
