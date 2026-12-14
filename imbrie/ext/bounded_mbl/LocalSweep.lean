import imbrie.ext.bounded_mbl.LocalSweepStep

/-! # A volume-independent local interaction bound after the physical sweep -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Enlarge a ball by the gates of one color that intersect it. -/
private def layerRegion (d color : ℕ) (i : Fin L) (r : ℕ) : Finset (Fin L) :=
  ball i r ∪ ((Finset.univ.filter fun k : Fin L =>
    k.val%(2*d+1) = color ∧ ¬ Disjoint (ball k d) (ball i r)).biUnion fun k => ball k d)

private theorem layerRegion_subset (d c : ℕ) (i : Fin L) (r : ℕ) :
    layerRegion d c i r ⊆ ball i (r+2*d) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact ball_subset_ball (by rw [Nat.dist_self]; omega) h
  · obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨y,hy,hi⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2.2
    simp [ball] at hx hy hi ⊢
    omega

private theorem layerRegion_stable {d : ℕ} {k : Fin L} {c : ℕ} (hk : k.val%(2*d+1) = c) (i : Fin L) (r : ℕ) :
    ball k d ⊆ layerRegion d c i r ∨ Disjoint (ball k d) (layerRegion d c i r) := by
  by_cases hd : Disjoint (ball k d) (ball i r)
  · right
    apply Finset.disjoint_left.mpr
    intro x hx hm
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.disjoint_left.mp hd hx h
    · obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hbc,hbd⟩ := (Finset.mem_filter.mp hb).2
      have hm : k.val ≡ b.val [MOD 2*d+1] := hk.trans hbc.symm
      have he : k = b := Fin.ext (hm.eq_of_abs_lt (by
        simp [ball] at hx hx'; rw [abs_lt]; constructor <;> omega))
      exact hbd (he ▸ hd)
  · left
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hd⟩,hx⟩)

/-- An exact decomposition with one error term per removed bond. Active bonds
still have a zero error term. -/
def SweepRemainder (H : Op L) (K : Finset (Fin L) → Op L)
    (active : Finset (Fin L)) (Z : Fin L → Finset (Fin L)) (B : ℝ) : Prop :=
  ∃ (U : unitaryGroup (Config L) ℂ) (E : Fin L → Op L),
    inEigenbasis U H = K active + ∑ k, E k ∧
      (∀ i P, MFI.SupportedOn (Z i) (inEigenbasis U (siteOp i P))) ∧
      ∀ k, MFI.SupportedOn (Z k) (E k) ∧ ‖E k‖ ≤ B ∧ (E k).IsHermitian ∧ (k ∈ active → E k = 0)

theorem SweepRemainder.mono {H : Op L} {K} {active Z B} (h : SweepRemainder H K active Z B)
    {Y : Fin L → Finset (Fin L)} (hs : ∀ i, Z i ⊆ Y i) : SweepRemainder H K active Y B := by
  obtain ⟨U,E,he,hsite,hh⟩ := h
  exact ⟨U,E,he,fun i P => (hsite i P).mono (hs i),fun k => ⟨(hh k).1.mono (hs k),(hh k).2⟩⟩

private theorem SweepRemainder.erase {H : Op L} {K} {active Z B} (h : SweepRemainder H K active Z B)
    {d : ℕ} {j : Fin L} (hj : j ∈ active) (S : unitaryGroup (Config L) ℂ) (hS : MFI.SupportedOn (ball j d) (S : Op L))
    (stable : ∀ k, ball j d ⊆ Z k ∨ Disjoint (ball j d) (Z k))
    (hs : MFI.SupportedOn (Z j) (inEigenbasis S (K active) - K (active.erase j)))
    (hn : ‖inEigenbasis S (K active) - K (active.erase j)‖ ≤ B)
    (hD : (inEigenbasis S (K active) - K (active.erase j)).IsHermitian) :
    SweepRemainder H K (active.erase j) Z B := by
  classical
  obtain ⟨U,E,he,hsite,hh⟩ := h
  let D := inEigenbasis S (K active) - K (active.erase j)
  let F (k : Fin L) := inEigenbasis S (E k) + if k = j then D else 0
  have hframe (A : Op L) : inEigenbasis (S*U) A = inEigenbasis S (inEigenbasis U A) := by
    simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
  refine ⟨S*U,F,?_,?_,?_⟩
  · rw [hframe,he]
    simp only [F,D,inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    abel
  · intro i P
    rw [hframe]
    exact supported_conjugate hS (hsite i P) (stable i)
  · intro k
    by_cases heq : k = j
    · subst k
      have he0 := (hh j).2.2.2 hj
      simpa [F,he0,inEigenbasis] using
        (show MFI.SupportedOn (Z j) D ∧ ‖D‖ ≤ B ∧ D.IsHermitian ∧ (j ∈ active.erase j → D = 0) from
          ⟨hs,hn,hD,fun hmem => False.elim (Finset.notMem_erase _ _ hmem)⟩)
    · have hF : F k = inEigenbasis S (E k) := by simp [F,heq]
      rw [hF,norm_inEigenbasis]
      refine ⟨supported_conjugate hS (hh k).1 (stable k),(hh k).2.1,isHermitian_inEigenbasis (hh k).2.2.1,?_⟩
      intro hmem
      simp [(hh k).2.2.2 (Finset.mem_of_mem_erase hmem),inEigenbasis]

/-- Gates may be applied in any order when each tracked region either contains
or is disjoint from each gate support. -/
theorem sweep_stable_layer {H : Op L} {K : Finset (Fin L) → Op L}
    {G : Finset (Fin L)} {B : ℝ} {d R : ℕ} {Z : Fin L → Finset (Fin L)} (covers : ∀ j, ball j R ⊆ Z j)
    (hH : ∀ T, (K T).IsHermitian)
    (rotate : ∀ j ∈ G, ∀ T, j ∈ T → ∃ S : unitaryGroup (Config L) ℂ,
      MFI.SupportedOn (ball j d) (S : Op L) ∧
      MFI.SupportedOn (ball j R) (inEigenbasis S (K T) - K (T.erase j)) ∧
      ‖inEigenbasis S (K T) - K (T.erase j)‖ ≤ B)
    (F : Finset (Fin L)) (hg : ∀ j ∈ F, j ∈ G ∧ ∀ k, ball j d ⊆ Z k ∨ Disjoint (ball j d) (Z k))
    (active : Finset (Fin L)) (hF : F ⊆ active)
    (h : SweepRemainder H K active Z B) :
    SweepRemainder H K (active \ F) Z B := by
  classical
  induction F using Finset.induction_on generalizing active with
  | empty => simpa using h
  | @insert j g hj ih =>
    have hmem := hF (Finset.mem_insert_self ..)
    obtain ⟨hgood,stable⟩ := hg j (Finset.mem_insert_self ..)
    obtain ⟨S,hS,hs,hn⟩ := rotate j hgood active hmem
    have h' := h.erase hmem S hS stable (hs.mono (covers j)) hn ((isHermitian_inEigenbasis (hH _)).sub (hH _))
    have next := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)) (active.erase j) (by
      intro k hk
      exact Finset.mem_erase.mpr ⟨fun e => hj (e ▸ hk),hF (Finset.mem_insert_of_mem hk)⟩) h'
    have eq : active.erase j \ g = active \ insert j g := by ext k; simp; tauto
    rwa [eq] at next

/-- Compose local elimination steps in disjoint layers. Both the range of
the gates and the radius of the incoming interaction can vary between sweeps. -/
theorem sweep_local {H : Op L} {K : Finset (Fin L) → Op L} (G : Finset (Fin L))
    (d R : ℕ) (B : ℝ) (hH : ∀ T, (K T).IsHermitian)
    (start : SweepRemainder H K Finset.univ (fun i => ball i R) B)
    (rotate : ∀ j ∈ G, ∀ T, j ∈ T → ∃ S : unitaryGroup (Config L) ℂ,
      MFI.SupportedOn (ball j d) (S : Op L) ∧
      MFI.SupportedOn (ball j R) (inEigenbasis S (K T) - K (T.erase j)) ∧
      ‖inEigenbasis S (K T) - K (T.erase j)‖ ≤ B) :
    SweepRemainder H K (Finset.univ \ G) (fun i => ball i (R+2*d*(2*d+1))) B := by
  classical
  let active (n : ℕ) := Finset.univ \ G.filter fun j => j.val%(2*d+1) < n
  have stage (n : ℕ) : SweepRemainder H K (active n) (fun j => ball j (R+2*d*n)) B := by
    induction n with
    | zero =>
      simpa [active] using start
    | succ n ih =>
      let g := G.filter fun j => j.val%(2*d+1) = n
      have sub : g ⊆ active n := by
        intro k hk
        have hc := (Finset.mem_filter.mp hk).2
        simp [active,hc]
      have pass := sweep_stable_layer (Z := fun i => layerRegion d n i (R+2*d*n))
        (fun j => (ball_subset_ball (by rw [Nat.dist_self]; omega) : ball j R ⊆ ball j (R+2*d*n)).trans Finset.subset_union_left) hH rotate g
        (fun k hk => ⟨(Finset.mem_filter.mp hk).1,fun i => layerRegion_stable (Finset.mem_filter.mp hk).2 i _⟩) (active n) sub
        (ih.mono fun _ => Finset.subset_union_left)
      have eq : active n \ g = active (n+1) := by
        ext k
        by_cases hk : k ∈ G
        · simp [active,g,hk]; omega
        · simp [active,g,hk]
      rw [eq] at pass
      exact pass.mono fun k => (layerRegion_subset ..).trans
        (ball_subset_ball (by rw [Nat.dist_self,Nat.mul_succ]; omega))
  have he : active (2*d+1) = Finset.univ \ G := by
    ext k; simp [active,Nat.mod_lt _ (by omega : 0 < 2*d+1)]
  exact he ▸ stage (2*d+1)

/-- The full sweep has a decomposition into bounded-range interaction terms,
one per removed bond. Both the radius and the norm bound are independent of
the chain length, the retained bonds and their placement. -/
theorem physical_first_sweep_local {J Δ δ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (ω : Disorder) (o L : ℕ) :
    let G := goodHoppings J Δ ω o L δ
    ∃ (U : unitaryGroup (Config L) ℂ) (E : Fin L → Op L),
      inEigenbasis U (boxHam J Δ ω o L) = partialHam J Δ ω o (Finset.univ \ G) + ∑ k, E k ∧
      (∀ i P, MFI.SupportedOn (ball i 24) (inEigenbasis U (siteOp i P))) ∧
      ∀ k, MFI.SupportedOn (ball k 24) (E k) ∧
        ‖E k‖ ≤ sweepError J δ ∧ (E k).IsHermitian ∧ (k ∉ G → E k = 0) := by
  classical
  let G := goodHoppings J Δ ω o L δ
  let K := partialHam J Δ ω o (L := L)
  let H := boxHam J Δ ω o L
  let B := sweepError J δ
  have start : SweepRemainder H K Finset.univ (fun i => ball i 4) B := by
    have hden : 0 < δ-12*|J| := by linarith [abs_nonneg J]
    refine ⟨1,fun _ => 0,?_,?_,fun _ => ⟨fun _ _ _ => Commute.zero_right _,by dsimp [B,sweepError]; rw [norm_zero]; positivity,Matrix.isHermitian_zero,fun _ => rfl⟩⟩
    · simpa [H,K,partialHam,inEigenbasis] using boxHam_eq_zero_add_hopping (L := L) J Δ ω o
    · intro i P k hk Q
      have hki : k ≠ i := by intro e; subst k; simp [ball] at hk
      simpa [inEigenbasis] using (show Commute (siteOp k Q) (siteOp i P) from Anderson.siteOp_commute hki Q P)
  obtain ⟨U,E,hU,hsite,hs⟩ := sweep_local G 2 4 B (fun T => partialHam_isHermitian ..) start
    (fun _ hg T hj => goodHopping_local_step hδ hsmall hg T hj)
  exact ⟨U,E,hU,hsite,fun k => ⟨(hs k).1,(hs k).2.1,(hs k).2.2.1,fun hk => (hs k).2.2.2 (by simpa using hk)⟩⟩

end BoundedMBL
