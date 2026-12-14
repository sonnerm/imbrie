import imbrie.QAGaugeMirror
import imbrie.I1RLDefs

/-! # Inventory of a single pass

Apply both parts of the physical register to the actual pass. Group
the non-table atoms and low pending records by their anchor and grade,
retaining only anchors in the requested set.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RP I1RLDefs

namespace QAGauge
variable {L : ℕ} {V : Finset (Fin L)} {C D : ℝ} {A : ℕ} {P : PX.Params}
  {ω : Disorder} {X : State L}

theorem pending_register (h0 : J0 ω 0 X) (hH : GHist P ω 0 X) (y : Fin L) (p : ℕ)
    (s : Finset X.pend.idx)
    (hs : ∀ q ∈ s, (X.pend.entry q).anchor = y ∧ (X.pend.entry q).grade = p) :
    ∑ q ∈ s, |(X.pend.entry q).weight| ≤ X.Nres y p := by
  obtain ⟨hq, -, R, hR⟩ := hH
  have hw : ∀ q, 0 ≤ (X.pend.entry q).resW y p := fun q =>
    resW_nonneg _ (h0.pend q).2.2.1.le y p
  have hsum : Summable fun q => (X.pend.entry q).resW y p := resW_summable_of_pendGF hq y p
  have hraw : 0 ≤ ∑ r, (R.kind r).resW y p := by
    refine Finset.sum_nonneg fun r _ => ?_
    cases h : R.kind r with
    | res p' x α =>
      have := (hR.resData r p' x α h).2.1
      simp only [RawKind.resW]; split_ifs <;> linarith
    | _ => simp [RawKind.resW]
  calc
    _ = ∑ q ∈ s, (X.pend.entry q).resW y p := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [abs_of_nonneg (h0.pend q).2.2.1.le]
      simp [PRecord.resW,hs q hq]
    _ ≤ ∑' q, (X.pend.entry q).resW y p := hsum.sum_le_tsum _ fun q _ => hw q
    _ ≤ _ := by have := hR.resReg y p; linarith

theorem bare_register (hL : 0 < L) (hH : GHist P ω 0 X) (s : Finset X.aIdx)
    (hs : ∀ i ∈ s, ∃ src, (X.atom i).kind = .bare src ∧ bareSites src ⊆ V) :
    ∑ j ∈ s, |(X.atom j).weight| ≤ 3 * (V.card : ℝ) := by
  obtain ⟨R,hR⟩ := hH.raw
  let f : X.aIdx → Fin L ⊕ Fin (L+1) := fun i =>
    if h : i ∈ s then (hs i h).choose else .inl ⟨0,hL⟩
  have hf : ∀ i ∈ s, (X.atom i).kind = .bare (f i) ∧ bareSites (f i) ⊆ V := by
    intro i hi
    unfold f
    rw [dite_eq_left hi]
    exact (hs i hi).choose_spec
  have hinj : Set.InjOn f s := fun i hi j hj he =>
    hR.bareInjA i j (f i) (hf i hi).1 (by rw [he]; exact (hf j hj).1)
  have hcard : s.card ≤ 3 * V.card := by
    rw [← Finset.card_image_of_injOn hinj]
    refine bare_count V (s.image f) fun src hsrc => ?_
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hsrc
    obtain ⟨x,hx⟩ := NormDrel.bareSites_nonempty hL (f i)
    exact ⟨x,Finset.mem_inter.2 ⟨hx,(hf i hi).2 hx⟩⟩
  calc
    _ = ∑ _j ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun j hj => by simp [Atom.weight,(hf j hj).1]
    _ = s.card := by simp
    _ ≤ _ := by exact_mod_cast hcard

def cohort (V : Finset (Fin L)) (A : ℕ) (C D : ℝ) : ℝ :=
  (V.card : ℝ) * A * (C * D ^ A)

theorem group_cohort {ι : Type} (s : Finset ι) (f : ι → Fin L × ℕ) (w : ι → ℝ)
    (h : ∀ i ∈ s, (f i).1 ∈ V ∧ (f i).2 < A)
    (hb : ∀ y p, p < A → ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, f i = (y,p)) →
      ∑ i ∈ t, w i ≤ C * D ^ A) :
    ∑ i ∈ s, w i ≤ cohort V A C D := by
  let T := V ×ˢ Finset.range A
  have hf : ∀ i ∈ s, f i ∈ T :=
    fun i hi => Finset.mem_product.2 ⟨(h i hi).1,Finset.mem_range.2 (h i hi).2⟩
  calc
    _ = ∑ z ∈ T, ∑ i ∈ s.filter (fun i => f i = z), w i :=
      (Finset.sum_fiberwise_of_maps_to hf w).symm
    _ ≤ ∑ _z ∈ T, C * D ^ A := by
      refine Finset.sum_le_sum ?_
      rintro ⟨y,p⟩ hp
      exact hb y p (Finset.mem_range.1 (Finset.mem_product.1 hp).2) _ (Finset.filter_subset _ _)
        fun _ hi => (Finset.mem_filter.1 hi).2
    _ = _ := by simp [T,cohort]

theorem pos_cohort (h0 : J0 ω 0 X) (hH : GHist P ω 0 X) (hL : 0 < L)
    (s : Finset X.aIdx)
    (hs : ∀ i ∈ s, ∃ p y α I, (X.atom i).kind = .pos p y α I ∧ y ∈ V ∧ p < A)
    (hb : ∀ y p, p < A → X.Npos y p ≤ C * D ^ A) :
    ∑ j ∈ s, |(X.atom j).weight| ≤ cohort V A C D := by
  let f : X.aIdx → Fin L × ℕ := fun i => match (X.atom i).kind with
    | .pos p y _ _ => (y,p)
    | _ => (⟨0,hL⟩,0)
  refine group_cohort s f _ ?_ ?_
  · intro i hi
    obtain ⟨p,y,α,I,hk,hy,hp⟩ := hs i hi
    simpa only [f,hk] using And.intro hy hp
  intro y p hp t hsub hf
  have ht : t ⊆ Finset.univ.filter (fun i => ∃ α I, (X.atom i).kind = .pos p y α I) := by
    intro i hi
    obtain ⟨q,z,α,I,hk,_,_⟩ := hs i (hsub hi)
    have he := hf i hi
    simp only [f,hk,Prod.mk.injEq] at he
    rw [he.1,he.2] at hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,α,I,hk⟩
  refine le_trans ?_ ((PX.PW.hist_posReg_inline P ω 0 h0 hH y p).trans (hb y p hp))
  rw [Finset.sum_congr (s₁ := t) rfl (g := fun i => (X.atom i).weight)
    (fun i _ => abs_of_nonneg (WeakA.atom_weight_pos ω 0 h0 i).le)]
  exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (WeakA.atom_weight_pos ω 0 h0 i).le)

structure Inventory (X : State L) (V : Finset (Fin L)) (A : ℕ) (C D : ℝ) : Prop where
  atoms : ∀ s : Finset X.aIdx, (∀ i ∈ s, ¬ (X.atom i).IsTable ∧ kindSupp (X.atom i).kind ⊆ V) →
    ∑ i ∈ s, |(X.atom i).weight| ≤ 3 * (V.card : ℝ) + cohort V A C D
  pending : ∀ s : Finset X.pend.idx, (∀ q ∈ s, (X.pend.entry q).anchor ∈ V ∧
    (X.pend.entry q).grade < A) → ∑ q ∈ s, |(X.pend.entry q).weight| ≤ cohort V A C D

theorem inventory_of (h0 : J0 ω 0 X) (hH : GHist P ω 0 X) (hL : 0 < L)
    (h4 : ∀ j p y α I, (X.atom j).kind = .pos p y α I → p < A)
    (hpos : ∀ y p, p < A → X.Npos y p ≤ C * D ^ A)
    (hres : ∀ y p, p < A → X.Nres y p ≤ C * D ^ A) : Inventory X V A C D := by
  constructor
  · intro s hs
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => (X.atom i).IsBare)]
    refine add_le_add (bare_register hL hH _ ?_) (pos_cohort h0 hH hL _ ?_ hpos)
    · intro i hi
      obtain ⟨hi,src,hk⟩ := Finset.mem_filter.1 hi
      refine ⟨src,hk,?_⟩
      simpa only [hk,kindSupp] using (hs i hi).2
    intro i hi
    obtain ⟨hi,hb⟩ := Finset.mem_filter.1 hi
    cases hk : (X.atom i).kind with
    | bare src => exact (hb ⟨_,hk⟩).elim
    | table K r => exact ((hs i hi).1 ⟨_,_,hk⟩).elim
    | pos p y α I =>
      refine ⟨p,y,α,I,rfl, (hs i hi).2 ?_, h4 i _ _ _ _ hk⟩
      rw [hk,kindSupp]
      exact Finset.mem_insert_self ..
  · intro s hs
    refine group_cohort s (fun q => ((X.pend.entry q).anchor,(X.pend.entry q).grade)) _ hs ?_
    intro y p hp t _ ht
    exact (pending_register h0 hH y p t (fun i hi => Prod.mk.inj (ht i hi))).trans (hres y p hp)

theorem raw_pow_le {p : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 1 ≤ D) (hp : p ≤ A) :
    (1 + (p : ℝ)) ^ 5 * d ^ p ≤ (32 * D) ^ A := by
  have h1 : 1 + (p : ℝ) ≤ 2 ^ p := by
    rw [add_comm]
    exact_mod_cast I1G1Aux.succ_le_two_pow p
  calc
    _ ≤ ((2 : ℝ) ^ p) ^ 5 * D ^ p :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (pow_le_pow_left₀ hd hdD _)
        (pow_nonneg hd _) (by positivity)
    _ = (32 * D) ^ p := by rw [← pow_mul,mul_comm p 5,pow_mul,← mul_pow]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hp

theorem physical_inventory {F : QPRun.RuleFam} {γ C₀ θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C₀ θ0 β' K) (hu : AJGood.UnitBox ω)
    (hL : 0 < L) (V : Finset (Fin L)) (m : ℕ) (hA : (F.P γ).a (m+2) ≤ A)
    (hD : 1 ≤ D) (hdD : ∀ j, (F.P γ).Dprev j ≤ D) :
    Inventory (Physical F γ ω m) V A (F.P γ).Cres (32 * D) := by
  let P := F.Pr γ ω
  let Y := (F.runAt γ ω L m).1
  let Z := gpassZ P Y
  have hG := (QPFacts.run_inv h hu L m).1
  have hV : P.Valid := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 h.valid
  have hp := gpassZ_laws (L := L) P ω 0 θ0 K hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hu
  have hi := hp.inter Y hG
  have hJ := hp.j10 Y hG
  have h4 : P.b Z.st.k ≤ A := by
    have hk : Z.st.k = m + 1 := QPKeys.clock F γ ω L m
    rw [hk]
    exact hA
  have hsame : ∀ j, P.Dprev j = (F.P γ).Dprev j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Params.Dprev,Params.Dprev,ih]; rfl
  have hdD' : P.Dprev (Z.st.k + 1) ≤ D := (hsame _).trans_le (hdD _)
  have hd := PX.Dprev_nonneg P (Z.st.k + 1)
  have hC : 2 ≤ P.Cres := hV.Cres
  refine inventory_of hi.j0 (hp.hist Y hG) hL (fun j p y α I he => (hi.j4pos j p y α I he).trans_le h4) ?_ ?_
  · intro y p hp'
    refine (hJ.Npos y p).trans ?_
    change P.Dprev (Z.st.k + 1) ^ p ≤ P.Cres * (32 * D) ^ A
    exact (pow_le_pow_left₀ hd (hdD'.trans (by linarith : D ≤ 32 * D)) _).trans
      ((pow_le_pow_right₀ (by linarith) hp'.le).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))
  intro y p hp'
  refine (hJ.Nres y p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_pow_le hd hdD' hD hp'.le) (by linarith)

section Pullback

variable {Y Z : GState L}

theorem Inventory.atoms_local (h : Inventory Z.st V A C D) (E : LocIso V Y Z)
    (s : Finset Y.st.aIdx) (hs : ∀ i ∈ s, ¬ (Y.st.atom i).IsTable ∧ aSupp Y i ⊆ V) :
    ∑ i ∈ s, |(Y.st.atom i).weight| ≤ 3 * (V.card : ℝ) + cohort V A C D := by
  let a : s → ASub V Y := fun i => ⟨i.1,(hs _ i.2).2⟩
  let f : s → Z.st.aIdx := fun i => (E.ea (a i)).1
  have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : ASub V Y => z.1)
    (E.ea.injective (Subtype.ext he) : a i = a j))
  have hk : ∀ i, (Z.st.atom (f i)).kind = (Y.st.atom i.1).kind := by
    intro i
    have he : I1ZDefs.eraseρ (Z.st.atom (f i)).kind = I1ZDefs.eraseρ (Y.st.atom i.1).kind :=
      E.ea_kind (a i)
    cases h1 : (Y.st.atom i.1).kind with
    | table K r => exact ((hs _ i.2).1 ⟨_,_,h1⟩).elim
    | _ =>
      cases h2 : (Z.st.atom (f i)).kind <;> rw [h1,h2] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
      exact he
  refine le_trans ?_ (h.atoms (Finset.univ.image f) ?_)
  · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp only [Atom.weight,hk])
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
  rw [show (Z.st.atom (f i)).IsTable = (Y.st.atom i.1).IsTable from by simp only [Atom.IsTable,hk],hk]
  exact ⟨(hs _ i.2).1,Finset.subset_union_right.trans (hs _ i.2).2⟩

theorem Inventory.pending_local (h : Inventory Z.st V A C D) (E : LocIso V Y Z)
    (s : Finset Y.st.pend.idx) (hs : ∀ q ∈ s, pSupp Y q ⊆ V ∧ (Y.ori q).I.Nonempty ∧
      (Y.st.pend.entry q).grade < A) :
    ∑ q ∈ s, |(Y.st.pend.entry q).weight| ≤ cohort V A C D := by
  let a : s → PSub V Y := fun i => ⟨i.1,(hs _ i.2).1,(hs _ i.2).2.1⟩
  let f : s → Z.st.pend.idx := fun i => (E.ep (a i)).1
  have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : PSub V Y => z.1)
    (E.ep.injective (Subtype.ext he) : a i = a j))
  refine le_trans ?_ (h.pending (Finset.univ.image f) ?_)
  · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg abs (E.ep_weight (a i)).symm)
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
  unfold f
  rw [E.ep_anchor,E.ep_grade]
  exact ⟨(hs _ i.2).1 (anchor_mem_pSupp Y _),(hs _ i.2).2.2⟩

end Pullback
end QAGauge
