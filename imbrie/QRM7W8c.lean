import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPRun

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RP QPRun QPBXTC

namespace QRM7
variable {L : ℕ}

theorem w8c_winS_mono (Pt : Partition L) (B : Finset (Fin Pt.n)) {l l' r r' : ℕ}
    (hl : l ≤ l') (hr : r ≤ r') : QLWin.winS Pt B l r ⊆ QLWin.winS Pt B l' r' := by
  intro s hs
  rw [QLWin.mem_winS] at hs ⊢
  omega

theorem w8c_zc_loc (X : State L) (j : X.aIdx) (W : Finset (Fin L)) (u u' : Config L)
    (h : ∀ s ∈ W, u s = u' s) : QLShell.zc X j W u = QLShell.zc X j W u' := by
  funext s
  unfold QLShell.zc MBL.splice
  by_cases h1 : s ∈ X.part.phys (X.atom j).book
  · by_cases h2 : s ∈ W
    · simp [h1, h2, h s h2]
    · simp [h1, h2]
  · simp [h1]

theorem w8c_zeta_loc (X : State L) (i : X.ord.idx) (j : X.aIdx) {l r : ℕ} (W : Finset (Fin L))
    (hW : wd X i l r ⊆ W) (u u' : Config L) (h : ∀ s ∈ W, u s = u' s) :
    zeta X i j l r u = zeta X i j l r u' :=
  w8c_zc_loc X j _ u u' fun s hs => h s (hW hs)

theorem w8c_gap_loc (X : State L) (i : X.ord.idx) {l r : ℕ} (W : Finset (Fin L))
    (hW : wd X i l r ⊆ W) (u u' v v' : Config L)
    (hu : ∀ s ∈ W, u s = u' s) (hv : ∀ s ∈ W, v s = v' s) :
    (Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
      (Weak.frame X i).gap l r (Transfer.enc X.part u') (Transfer.enc X.part v') := by
  unfold PV.Frame.gap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Δ_wd, Δ_wd]
  rw [w8c_zeta_loc X i j W hW u u' hu, w8c_zeta_loc X i j W hW v v' hv]

theorem w8c_kz_loc (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) (u u' v v' : Config L)
    (hu : ∀ s ∈ QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t), u s = u' s)
    (hv : ∀ s ∈ QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t), v s = v' s) :
    QPBXTC.kz P X i t u v = QPBXTC.kz P X i t u' v' := by
  have g : ∀ l r : ℕ, l ≤ QLWin.dl t → r ≤ QLWin.dr t →
      (Weak.frame X i).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
      (Weak.frame X i).gap l r (Transfer.enc X.part u') (Transfer.enc X.part v') :=
    fun l r hl hr => w8c_gap_loc X i _ (w8c_winS_mono _ _ hl hr) u u' v v' hu hv
  cases t with
  | base => simp only [kz]; rw [g 0 0 (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | oneL l j =>
    simp only [kz]
    rw [g (l+1) 0 (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g l 0 (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | oneR r j =>
    simp only [kz]
    rw [g 0 (r+1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g 0 r (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixD l r j =>
    simp only [kz]
    rw [g (l+1) (r+1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g (l+1) r (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixBC l r j k =>
    simp only [kz]
    rw [g (l+1) (r+1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g l r (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g l (r+1) (by simp [QLWin.dl]) (by simp [QLWin.dr])]
  | mixBE l r j k =>
    simp only [kz]
    rw [g (l+1) r (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g (l+1) (r+1) (by simp [QLWin.dl]) (by simp [QLWin.dr]),
      g l r (by simp [QLWin.dl]) (by simp [QLWin.dr])]

theorem w8c_numF_loc (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) (k : Fin t.conns.length) (Y : Op L)
    (u u' v v' : Config L)
    (hu : ∀ s ∈ QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t), u s = u' s)
    (hv : ∀ s ∈ QLWin.winS X.part (X.ord.entry i).book (QLWin.dl t) (QLWin.dr t), v s = v' s) :
    QPBXTC.numF (QPBXTC.numD X i t k) Y u v = QPBXTC.numF (QPBXTC.numD X i t k) Y u' v' := by
  have z : ∀ (j : X.aIdx) (l r : ℕ), l ≤ QLWin.dl t → r ≤ QLWin.dr t →
      (zeta X i j l r u = zeta X i j l r u') ∧ (zeta X i j l r v = zeta X i j l r v') :=
    fun j l r hl hr => ⟨w8c_zeta_loc X i j _ (w8c_winS_mono _ _ hl hr) u u' hu,
      w8c_zeta_loc X i j _ (w8c_winS_mono _ _ hl hr) v v' hv⟩
  have hnum : ∀ d : NumD L, (∀ p ∈ d, p.2 u = p.2 u' ∧ p.2 v = p.2 v') →
      numF d Y u v = numF d Y u' v' := by
    intro d hd
    unfold numF numV
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [(hd p hp).1, (hd p hp).2]
  apply hnum
  intro p hp
  unfold numD at hp
  have hd : ∀ d ∈ numDs X i t, ∀ p ∈ d, p.2 u = p.2 u' ∧ p.2 v = p.2 v' := by
    intro d hd p hp
    cases t with
    | base => simp [numDs] at hd
    | oneL l j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact z j _ _ (by simp [QLWin.dl]) (by simp [QLWin.dr])
    | oneR r j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact z j _ _ (by simp [QLWin.dl]) (by simp [QLWin.dr])
    | mixD l r j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dQuad, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact z j _ _ (by simp [QLWin.dl]) (by simp [QLWin.dr])
    | mixBC l r j k' =>
      simp only [numDs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;>
        exact z _ _ _ (by simp [QLWin.dl]) (by simp [QLWin.dr])
    | mixBE l r j k' =>
      simp only [numDs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;>
        exact z _ _ _ (by simp [QLWin.dl]) (by simp [QLWin.dr])
  have hg : ∀ (l : List (NumD L)) (n : ℕ), (l.getD n [] ∈ l) ∨ l.getD n [] = [] := by
    intro l n
    by_cases h : n < l.length
    · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    · right; rw [List.getD_eq_default _ _ (not_lt.1 h)]
  rcases hg (numDs X i t) k.val with h | h
  · exact hd _ h p hp
  · rw [h] at hp; simp at hp

theorem w8c_conjTall_strong {I : Inter L} (g : StrongData I) (hs : IsStrong g)
    (K : Finset (Fin g.part.n)) {A : Op L} (hA : MFI.SupportedOn (g.part.phys K) A) :
    MFI.SupportedOn (g.part.phys K) ((g.Tall : Op L) * A * star (g.Tall : Op L)) := by
  unfold StrongData.Tall
  refine I1MStep.conj_gates_supp _ hA _ (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
    exact hs.T_supp c'
  · obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
    by_cases hc : c' ∈ K
    · exact Or.inl (g.part.cell_subset_phys hc)
    · exact Or.inr (I1MPass.disj_cell_phys _ hc)

theorem w8c_conjTall_aux {I : Inter L} (g : StrongData I) (hg : IsStrong g ∨ (g.Tall : Op L) = 1)
    (K : Finset (Fin g.part.n)) {A : Op L} (hA : MFI.SupportedOn (g.part.phys K) A) :
    MFI.SupportedOn (g.part.phys K) ((g.Tall : Op L) * A * star (g.Tall : Op L)) := by
  rcases hg with hs | h1
  · exact w8c_conjTall_strong g hs K hA
  · rw [h1]; simpa using hA

theorem w8c_conjTall_run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L t : ℕ)
    (K : Finset (Fin (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2).part.n)) {A : Op L}
    (hA : MFI.SupportedOn ((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2).part.phys K) A) :
    MFI.SupportedOn ((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
      (F.runAt γ ω L t).2).part.phys K)
      (((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
        (F.runAt γ ω L t).2).Tall : Op L) * A *
       star ((safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
        (F.runAt γ ω L t).2).Tall : Op L)) := by
  refine w8c_conjTall_aux _ ?_ K hA
  by_cases h : IsGated (F.Pr γ ω) (ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L t).1 (F.runAt γ ω L t).2)
  · left
    rw [safeDataZ_eq (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) _ _ h]
    exact h.strong
  · right
    have hs : safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L t).1
        (F.runAt γ ω L t).2 = PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1) := by
      unfold safeDataZ
      simp only [h, ↓reduceIte]
    have h0 : (PX.RS.fallback (F.Pr γ ω) (gpassZ (F.Pr γ ω) (F.runAt γ ω L t).1)).Tall = 1 :=
      PX.gates_one _
    rw [hs, h0]
    rfl

end QRM7
