import Target

noncomputable section
namespace OrthoRep
open Matrix Set Filter Topology
variable {k n : ℕ}

lemma transport {I : Type} [Fintype I] (A : Matrix I (Fin k) ℝ)
    (li : LinearIndependent ℝ A.row) (v : Fin k → ℝ) (hv : A *ᵥ v = 0) :
    ∃ f : Matrix I (Fin k) ℝ → Fin k → ℝ, Continuous f ∧ f A = v ∧
      ∀ B, B *ᵥ f B = 0 := by
  classical
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp li.mulVec_surjective
  refine ⟨fun B => (B * R).det • v - R *ᵥ ((B * R).adjugate *ᵥ (B *ᵥ v)), ?_, ?_, ?_⟩
  · have hc : Continuous (fun B : Matrix I (Fin k) ℝ => B * R) :=
      continuous_id.matrix_mul continuous_const
    exact (hc.matrix_det.smul continuous_const).sub
      (continuous_const.matrix_mulVec (hc.matrix_adjugate.matrix_mulVec
        (continuous_id.matrix_mulVec continuous_const)))
  · simp [hR,hv]
  · intro B
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec _ B R, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec, sub_self]

abbrev Rep (n k : ℕ) := Fin n → Fin k → ℝ

def Free (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  LinearIndependent ℝ (fun i : S => p i)

def Full (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ k → Free T p

def Orth (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬G.Adj i j → p i ⬝ᵥ p j = 0

lemma full_open (S : Finset (Fin n)) : IsOpen {p : Rep n k | Full S p} := by
  simp only [Full, Free, ofPred_forall]
  refine isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin k → ℝ) (ι := ↥T)).preimage
    (show Continuous (fun p : Rep n k => fun i : T => p i) by fun_prop)

lemma Full.mono {S T : Finset (Fin n)} {p : Rep n k} (h : Full S p) (e : T ⊆ S) :
    Full T p := fun U hu => h U (hu.trans e)

lemma Orth.mono {S T : Finset (Fin n)} {p : Rep n k} {G : SimpleGraph (Fin n)}
    (h : Orth G S p) (e : T ⊆ S) : Orth G T p :=
  fun i hi j hj => h i (e hi) j (e hj)

end OrthoRep


namespace OrthoRep
open Matrix Finset
variable {k n : ℕ} {S : Finset (Fin n)} {x y : Fin n} {p q : Rep n k}
  {G : SimpleGraph (Fin n)}

lemma Full.congr (h : Full S p) (e : ∀ i ∈ S, p i = q i) : Full S q := by
  intro T ht hc
  have eq : (fun i : T => q i) = fun i : T => p i :=
    funext fun i => (e i (ht i.property)).symm
  unfold Free
  rw [eq]
  exact h T ht hc

lemma patch (h : Orth G (S.erase x) p) (v : Fin k → ℝ)
    (e : ∀ i ∈ S.erase x, ¬G.Adj x i → p i ⬝ᵥ v = 0) :
    Orth G S (Function.update p x v) := by
  intro i hi j hj ne na
  by_cases a : i = x
  · subst i
    rw [Function.update_self, Function.update_of_ne ne.symm, dotProduct_comm]
    exact e _ (mem_erase.mpr ⟨ne.symm,hj⟩) na
  by_cases b : j = x
  · subst j
    rw [Function.update_self, Function.update_of_ne ne]
    exact e _ (mem_erase.mpr ⟨ne,hi⟩) (fun l => na l.symm)
  rw [Function.update_of_ne a, Function.update_of_ne b]
  exact h _ (mem_erase.mpr ⟨a,hi⟩) _ (mem_erase.mpr ⟨b,hj⟩) ne na

def Linked (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), k < S.card → ∀ U : Finset (Fin n), U ⊆ S → U.Nonempty →
    U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ G.Adj i j

lemma restore (conn : Linked G k) (hp : Orth G S p) (hx : x ∈ S) (edge : G.Adj x y)
    (hf : Full (S.erase y) p) :
    ∃ f : Rep n k → Rep n k, Continuous f ∧ f p = p ∧
      ∀ q, Orth G (S.erase x) q → Orth G S (f q) ∧ ∀ i ∈ S.erase x, q i = f q i := by
  classical
  let T := (S.erase x).filter fun i => ¬G.Adj x i
  have ht : T ⊆ S.erase y := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun l => b (l.symm ▸ edge),(mem_erase.mp a).2⟩
  have hc : T.card ≤ k := by
    by_contra! hk
    obtain ⟨i,hi,j,hj,_,adj⟩ := conn (insert x T)
      (hk.trans_le (card_le_card (subset_insert _ _))) {x}
      (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty x) (by
        obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
        intro he
        have eq := mem_singleton.mp (show u ∈ ({x} : Finset (Fin n)) from
          he.symm ▸ mem_insert_of_mem hu)
        exact (mem_erase.mp (mem_filter.mp hu).1).1 eq)
    rw [mem_singleton] at hi
    subst i
    rcases mem_insert.mp hj with eq|hm
    · exact adj.ne eq.symm
    exact (mem_filter.mp hm).2 adj
  let A : Rep n k → Matrix T (Fin k) ℝ := fun r => Matrix.of fun i => r i
  have zero : A p *ᵥ p x = 0 := by
    ext i
    obtain ⟨a,b⟩ := mem_filter.mp i.property
    obtain ⟨c,d⟩ := mem_erase.mp a
    exact hp _ d _ hx c (fun l => b l.symm)
  obtain ⟨g,cg,eg,hg⟩ := transport (A p) (hf T ht hc) _ zero
  refine ⟨fun r => Function.update r x (g (A r)), ?_, ?_, ?_⟩
  · have ca : Continuous A := continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply (i : Fin n))
    apply continuous_pi
    intro i
    by_cases e : i = x
    · subst i
      simp only [Function.update_self]
      exact cg.comp ca
    simp only [Function.update_of_ne e]
    exact continuous_apply _
  · simp only [eg,Function.update_eq_self]
  · intro r hr
    refine ⟨patch hr _ fun i hi ha => ?_,fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm⟩
    exact congrFun (hg (A r)) (⟨i,mem_filter.mpr ⟨hi,ha⟩⟩ : T)
end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def Improve (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ p : Rep n k, Orth G S p → Full (S.erase x) p →
    ∀ U : Set (Rep n k), IsOpen U → p ∈ U → ∃ q ∈ U, Orth G S q ∧ Full S q

def Possible (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (U : Set (Rep n k))
    (x : Fin n) : Prop := ∃ p ∈ U, Orth G S p ∧ Full (S.erase x) p

lemma swap (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    {U : Set (Rep n k)} (hu : IsOpen U) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (e : G.Adj x y) (a : Possible G S U y) : Possible G S U x := by
  obtain ⟨p,hp,hg,hf⟩ := a
  obtain ⟨f,hc,fp,fix⟩ := restore conn hg hx e hf
  obtain ⟨q,hq,gq,fq⟩ := ih x hx y (mem_erase.mpr ⟨e.ne.symm,hy⟩) p
    (hg.mono (erase_subset _ _)) (by
      rw [erase_right_comm]
      exact hf.mono (erase_subset _ _)) _ (hu.preimage hc) (by
        change f p ∈ U
        rwa [fp])
  exact ⟨f q,hq,(fix q gq).1,fq.congr (fix q gq).2⟩

lemma spread (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) {U : Set (Rep n k)} (hu : IsOpen U)
    {y : Fin n} (hy : y ∈ S) (a : Possible G S U y) :
    ∀ x ∈ S, Possible G S U x := by
  classical
  let A := S.filter (Possible G S U)
  have he : A = S := by
    by_contra ne
    obtain ⟨i,hi,j,hj,b,e⟩ := conn S big A (filter_subset _ _)
      ⟨y,mem_filter.mpr ⟨hy,a⟩⟩ ne
    exact b (mem_filter.mpr ⟨hj,swap conn ih hu hj (mem_filter.mp hi).1 e.symm
      (mem_filter.mp hi).2⟩)
  intro x hx
  exact (mem_filter.mp (show x ∈ A from he.symm ▸ hx)).2

end OrthoRep

namespace OrthoRep
open Matrix Finset Submodule Filter Topology
variable {k n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {p : Rep n k}

lemma free_full (h : Free S p) : Full S p := by
  intro T ht _
  exact LinearIndepOn.mono (show LinearIndepOn ℝ p (S : Set (Fin n)) from h)
    (show (T : Set (Fin n)) ⊆ S from ht)

lemma normal (p : Rep n k) (T : Finset (Fin n)) (ht : T.card < k) :
    ∃ u : Fin k → ℝ, (∀ i ∈ T, p i ⬝ᵥ u = 0) ∧
      u ∉ span ℝ (p '' (T : Set (Fin n))) := by
  let A : Matrix T (Fin k) ℝ := Matrix.of fun i => p i
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using ht))
  have e : A *ᵥ u = 0 := hu
  have h : ∀ i ∈ T, p i ⬝ᵥ u = 0 := fun i hi => congrFun e (⟨i,hi⟩ : T)
  refine ⟨u,h,fun he => ne (dotProduct_self_eq_zero.mp ?_)⟩
  suffices aux : ∀ v ∈ span ℝ (p '' (T : Set (Fin n))), v ⬝ᵥ u = 0 from aux u he
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    exact h i hi
  | zero => exact zero_dotProduct _
  | add x y _ _ ih jh => rw [add_dotProduct,ih,jh,add_zero]
  | smul a x _ ih => rw [smul_dotProduct,ih,smul_zero]

lemma small (hs : S.card ≤ k) : Improve G k S := by
  intro x hx p hg hf U hU hp
  let T := S.erase x
  have ht : T.card < k := (card_erase_lt_of_mem hx).trans_le hs
  have li : LinearIndepOn ℝ p (T : Set (Fin n)) := hf T (by rfl) ht.le
  by_cases a : p x ∈ span ℝ (p '' (T : Set (Fin n)))
  · obtain ⟨u,hu,nu⟩ := normal p T ht
    let f : ℝ → Rep n k := fun t => Function.update p x (p x + t • u)
    have cf : Continuous f := by
      apply continuous_pi
      intro i
      by_cases h : i = x
      · subst i
        simp only [f,Function.update_self]
        fun_prop
      simp only [f,Function.update_of_ne h]
      exact continuous_const
    have zero : f 0 = p := by simp [f]
    have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ∈ U :=
      (cf.continuousAt.continuousWithinAt) (hU.mem_nhds (zero.symm ▸ hp))
    obtain ⟨t,hu',ne⟩ := (ev.and self_mem_nhdsWithin).exists
    have nz : t ≠ 0 := ne
    refine ⟨f t,hu',patch (hg.mono (erase_subset _ _)) _ ?_,free_full ?_⟩
    · intro i hi na
      obtain ⟨e,b⟩ := mem_erase.mp hi
      rw [dotProduct_add,dotProduct_smul,hu i hi,hg _ b _ hx e (fun l => na l.symm),
        smul_zero,add_zero]
    have eq : Set.EqOn p (f t) (T : Set (Fin n)) := fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm
    have lj : LinearIndepOn ℝ (f t) (T : Set (Fin n)) := li.congr eq
    have ex : f t x ∉ span ℝ (f t '' (T : Set (Fin n))) := by
      rw [← eq.image_eq]
      simp only [f,Function.update_self]
      intro h
      have he := (span ℝ (p '' (T : Set (Fin n)))).sub_mem h a
      rw [add_sub_cancel_left] at he
      exact nu ((Submodule.smul_mem_iff _ nz).mp he)
    have fin := lj.insert ex
    rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
    exact fin
  have fin := li.insert a
  rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
  exact ⟨p,hp,hg,free_full fin⟩

end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

lemma large (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) : Improve G k S := by
  classical
  intro x hx p hg hf U ho hp
  have combine : ∀ T : Finset (Fin n), T ⊆ S →
      ∃ q ∈ U, Orth G S q ∧ Full (S.erase x) q ∧ ∀ y ∈ T, Full (S.erase y) q := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨p,hp,hg,hf,by simp⟩
    | @insert y T _ h =>
      intro ht
      obtain ⟨a,b⟩ := insert_subset_iff.mp ht
      obtain ⟨q,hq,gq,fq,wq⟩ := h b
      let V := U ∩ {r : Rep n k | Full (S.erase x) r} ∩
        {r : Rep n k | ∀ i ∈ T, Full (S.erase i) r}
      have op : IsOpen V := by
        refine (ho.inter (full_open _)).inter ?_
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => full_open _
      obtain ⟨r,⟨⟨hr,fr⟩,wr⟩,gr,yr⟩ := spread conn ih big op hx ⟨q,⟨⟨hq,fq⟩,wq⟩,gq,fq⟩ y a
      refine ⟨r,hr,gr,fr,?_⟩
      intro j hj
      rcases mem_insert.mp hj with e|e
      · subst j; exact yr
      exact wr j e
  obtain ⟨q,hq,gq,_,fq⟩ := combine S (by rfl)
  refine ⟨q,hq,gq,?_⟩
  intro T ht hc
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ S ⊆ T from
    fun e => big.not_ge ((card_le_card e).trans hc))
  exact fq y hy T (fun i hi => mem_erase.mpr ⟨fun e => ny (e ▸ hi),ht hi⟩) hc

theorem improve (conn : Linked G k) (S : Finset (Fin n)) : Improve G k S := by
  by_cases h : S.card ≤ k
  · exact small h
  exact large conn (fun x hx => improve conn (S.erase x)) (lt_of_not_ge h)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

theorem construct (conn : Linked G k) (S : Finset (Fin n)) :
    ∃ p : Rep n k, Orth G S p ∧ Full S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp [Orth],free_full ?_⟩
    exact linearIndependent_empty_type
  | @insert x S hx ih =>
    obtain ⟨p,hg,hf⟩ := ih
    let q := Function.update p x 0
    have gq : Orth G (insert x S) q :=
      patch (by rw [erase_insert hx]; exact hg) _ (by intros; exact dotProduct_zero _)
    have fq : Full ((insert x S).erase x) q := by
      rw [erase_insert hx]
      exact hf.congr fun i hi => (Function.update_of_ne (show i ≠ x from
        fun e => hx (e ▸ hi)) _ _).symm
    obtain ⟨r,_,hr,fr⟩ := improve conn _ x (mem_insert_self _ _) q gq fq
      Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨r,hr,fr⟩
end OrthoRep


namespace OrthoRep
open Finset Matrix Module
variable {n k d : ℕ} {p : Rep n k}

noncomputable def dep (p : Rep n k) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  (Matrix.of p).vecMulLinear

abbrev Null (p : Rep n k) := LinearMap.ker (dep p)

lemma null_sum {c : Fin n → ℝ} : c ∈ Null p ↔ ∑ i, c i • p i = 0 := by
  change c ᵥ* Matrix.of p = 0 ↔ _
  rw [vecMul_eq_sum]
  rfl

def restrictD (p : Rep n k) (T : Finset (Fin n)) : Null p →ₗ[ℝ] (T → ℝ) where
  toFun c i := c.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_inj (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Injective (restrictD p T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have z : ∀ i ∈ T, c.val i = 0 := fun i hi => congrFun hc (⟨i,hi⟩ : T)
  have H := hf Tᶜ (subset_univ _) (by rw [card_compl,Fintype.card_fin]; omega)
  have l : ∑ i : ↥(Tᶜ), c.val i • p i = 0 := by
    rw [Finset.sum_coe_sort (Tᶜ) (fun i => c.val i • p i)]
    rw [sum_subset (subset_univ _) (by
      intro i _ hi
      simp [z i (by simpa using hi)])]
    exact null_sum.mp c.property
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ T
  · exact z i hi
  exact Fintype.linearIndependent_iff.mp H (fun j => c.val j) l ⟨i,mem_compl.mpr hi⟩

lemma restrict_bij (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Bijective (restrictD p T) := by
  have inj := restrict_inj hf T ht
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
  have a := (dep p).finrank_range_add_finrank_ker
  have b := (dep p).range.finrank_le
  simp only [finrank_pi,Fintype.card_fin,Fintype.card_coe] at a b ⊢
  unfold Null
  omega

lemma nonzero_coords (hf : Full univ p) (hk : k < n) :
    ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i, c i ≠ 0 := by
  classical
  have aux : ∀ S : Finset (Fin n), ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i ∈ S, c i ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0,zero_mem _,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨c,hc,nc⟩ := ih
      obtain ⟨T,ht,_,eq⟩ := exists_subsuperset_card_eq
        (subset_univ ({x} : Finset (Fin n))) (n := n-k) (by simp; omega) (by simp)
      obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 1
      have bx : b.val x = 1 := congrFun hb (⟨x,ht (mem_singleton_self _)⟩ : T)
      obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset
        ((insert x S).image fun i => -c i / b.val i)
      refine ⟨c + t • b.val,add_mem hc ((Null p).smul_mem t b.property),?_⟩
      intro i hi
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : b.val i = 0
      · rcases mem_insert.mp hi with e|e
        · subst i; simp [bx] at h
        simpa [h] using nc i e
      intro e
      exact nt (mem_image.mpr ⟨i,hi,((eq_div_iff h).mpr (by linarith)).symm⟩)
  simpa using aux univ

end OrthoRep

namespace Allocation
open Finset
abbrev Vec (n d : ℕ) := Fin n × Fin d → ℝ
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)

def half (i j : Fin n) : Vec n d :=
  fun z => if z.1 = i then p i z.2 - p j z.2 else 0

def bar (i j : Fin n) : Vec n d := half p i j + half p j i

theorem bar_comm (i j : Fin n) : bar p i j = bar p j i := add_comm _ _

@[simp] theorem bar_diag (i : Fin n) : bar p i i = 0 := by
  ext z
  simp [bar,half]

theorem bar_eq_row (G : SimpleGraph (Fin n))
    (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    bar p e.val.1 e.val.2 = rigidityMatrix G p e := by
  ext z
  have h := e.property.1.ne
  simp only [bar,half,Pi.add_apply,rigidityMatrix]
  split_ifs with h1 h2 <;> grind

lemma pair_in (W : Finset (Fin n)) (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hne : x ≠ y) (L : Submodule ℝ (Vec n d))
    (f : Fin n → Fin n → Vec n d) (hs : f y x = f x y)
    (hz : ∑ e ∈ W ×ˢ W, f e.1 e.2 = 0)
    (ho : ∀ i ∈ W, ∀ j ∈ W, ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → f i j ∈ L) :
    f x y ∈ L := by
  let A := W ×ˢ W
  have ha : (x,y) ∈ A := mem_product.mpr ⟨hx,hy⟩
  have hb : (y,x) ∈ A.erase (x,y) :=
    mem_erase.mpr ⟨by simp [hne.symm], mem_product.mpr ⟨hy,hx⟩⟩
  let g := fun e : Fin n × Fin n => f e.1 e.2
  have hrest : ∑ e ∈ (A.erase (x,y)).erase (y,x), g e ∈ L := by
    apply L.sum_mem
    rintro ⟨i,j⟩ h
    simp only [A,mem_erase,mem_product,ne_eq,Prod.mk.injEq] at h
    exact ho i h.2.2.1 j h.2.2.2 h.2.1 h.1
  change ∑ e ∈ A, g e = 0 at hz
  rw [← add_sum_erase A g ha,← add_sum_erase _ g hb,← add_assoc] at hz
  have he : f x y + f y x ∈ L := by
    rw [show f x y + f y x = _ from eq_neg_of_add_eq_zero_left hz]
    exact L.neg_mem hrest
  rw [hs,← two_smul ℝ] at he
  exact (L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp he

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def supported (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n))
    (L : Submodule ℝ (Vec n d)) : Prop := ∀ i j, G.Adj i j → bar p i j ∈ L

noncomputable def rows (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) :=
  Submodule.span ℝ (Set.range (rigidityMatrix G p))

theorem rows_support (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    supported p G (rows p G) := by
  have h (i j : Fin n) (lt : i < j) (a : G.Adj i j) : bar p i j ∈ rows p G :=
    Submodule.subset_span ⟨⟨(i,j),lt,a⟩,(bar_eq_row p G ⟨(i,j),lt,a⟩).symm⟩
  intro i j a
  rcases a.ne.lt_or_gt with lt | gt
  · exact h i j lt a
  · rw [bar_comm]
    exact h j i gt a.symm

theorem rank_rows (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (rows p G) :=
  Matrix.rank_eq_finrank_span_row _

open SimpleGraph
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def orient (G : SimpleGraph (Fin n)) (e : Edge G) : G.edgeSet :=
  ⟨s(e.val.1,e.val.2),e.property.2⟩

lemma orient_bij (G : SimpleGraph (Fin n)) : Function.Bijective (orient G) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩ ⟨⟨u,v⟩,huv,_⟩ he
    change a < b at hab
    change u < v at huv
    have he' : s(a,b) = s(u,v) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab huv)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with h|h
      · exact ⟨⟨(a,b),h,he⟩,rfl⟩
      exact ⟨⟨(b,a),h,he.symm⟩,Subtype.ext Sym2.eq_swap⟩

lemma rank_le_edges (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank ≤ G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite (Edge G)
  let := Fintype.ofFinite G.edgeSet
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective _ (orient_bij G))]
  exact Matrix.rank_le_card_height _

theorem no_redundancy {G : SimpleGraph (Fin n)} (hr : rankRigid G p)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2) {x y : Fin n} (h : G.Adj x y)
    : bar p x y ∉ rows p (G.deleteEdges {s(x,y)}) := by
  intro hxy
  let H := G.deleteEdges {s(x,y)}
  have hs : supported p G (rows p H) := by
    intro i j hij
    by_cases h' : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hxy
      · rw [bar_comm]; exact hxy
    exact rows_support H p i j (deleteEdges_adj.mpr ⟨hij,h'⟩)
  have hle : rows p G ≤ rows p H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact hs _ _ e.property.2
  have hrank := Submodule.finrank_mono hle
  rw [← rank_rows,← rank_rows,show (rigidityMatrix G p).rank = _ from hr,← hc] at hrank
  have hlt : H.edgeSet.ncard < G.edgeSet.ncard := by
    unfold H
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x,y) ∈ G.edgeSet from h)
  exact hlt.not_ge (hrank.trans (rank_le_edges H p))
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G : SimpleGraph (Fin n)}

lemma equilibrium (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0) :
    ∑ e ∈ univ ×ˢ univ, w e.1 e.2 • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j, w i j • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h1, zero_mul, sub_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  exact (sum_congr rfl (fun j _ => congrArg (fun a : ℝ => a • half p i j) (sym j i))).trans
    (lone i)

theorem stress_impossible (hr : rankRigid G p) (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0)
    (support : ∀ i j, i ≠ j → ¬G.Adj i j → w i j = 0)
    (x : Fin n) (diag : w x x ≠ 0) : False := by
  have ex : ∃ y, x ≠ y ∧ w x y ≠ 0 := by
    by_contra! h
    have he := h0 x
    rw [sum_eq_single x (fun j _ ne => h j ne.symm) (by simp)] at he
    exact diag he
  obtain ⟨y,ne,nz⟩ := ex
  have a : G.Adj x y := Classical.byContradiction fun h => nz (support x y ne h)
  apply no_redundancy hr hc a
  let H := G.deleteEdges {s(x,y)}
  apply ((rows p H).smul_mem_iff nz).mp
  apply pair_in univ x y (mem_univ _) (mem_univ _) ne (rows p H)
    (fun i j => w i j • bar p i j) _ (equilibrium w sym h0 h1)
  · intro i _ j _ h g
    by_cases eq : i = j
    · subst i; simp
    by_cases adj : G.Adj i j
    · exact (rows p H).smul_mem _ (rows_support H p i j
        (deleteEdges_adj.mpr ⟨adj,fun e => (not_or.mpr ⟨h,g⟩) (Sym2.eq_iff.mp e)⟩))
    simp [support i j eq adj]
  · rw [sym y x,bar_comm]
end Allocation



namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma interpolate (hf : Full univ p) (hn : d + 1 + k = n)
    {S : Finset (Fin n)} (hs : S.card ≤ d + 1) (v : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, b ∈ Null p ∧ ∀ i ∈ S, b i = v i := by
  obtain ⟨T,sub,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simp; omega)
  obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 (fun i => v i)
  exact ⟨b.val,b.property,fun i hi => congrFun hb (⟨i,sub hi⟩ : T)⟩

lemma columns (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ u : Fin d → Fin n → ℝ, (∀ j, u j ∈ Null p) ∧
      ∀ b ∈ Null p, ∃ a : ℝ, ∃ t : Fin d → ℝ, b = a • c + ∑ j, t j • u j := by
  classical
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := d + 1) (by simp; omega)
  let e := T.equivFinOfCardEq ht
  let z : T := e.symm 0
  let w : Fin d → T := fun j => e.symm j.succ
  choose u hu he using fun j : Fin d => interpolate hf hn ht.le
    (fun i => if i = (w j).val then (1 : ℝ) else 0)
  refine ⟨u,hu,?_⟩
  intro b hb
  let a := b z / c z
  let t : Fin d → ℝ := fun j => b (w j) - a * c (w j)
  let r := a • c + ∑ j, t j • u j
  have hr : r ∈ Null p := add_mem ((Null p).smul_mem a hc)
    (Submodule.sum_mem _ fun j _ => (Null p).smul_mem _ (hu j))
  refine ⟨a,t,?_⟩
  suffices eq : (⟨b,hb⟩ : Null p) = ⟨r,hr⟩ from congrArg Subtype.val eq
  apply restrict_inj hf T (by omega)
  funext i
  change b i = a * c i + (∑ j, t j • u j) i
  rw [Finset.sum_apply]
  obtain ⟨l,rfl⟩ := e.symm.surjective i
  cases l using Fin.cases with
  | zero =>
    change b z = a * c z + ∑ j, (t j • u j) z
    have nz : ∀ j, z.val ≠ (w j).val := by
      intro j eq
      exact (Fin.succ_ne_zero j) (e.symm.injective (Subtype.ext eq)).symm
    simp [Pi.smul_apply,he _ _ z.property,nz,a,div_mul_cancel₀ _ (cn _)]
  | succ l =>
    change b (w l) = a * c (w l) + ∑ j, (t j • u j) (w l)
    have ew : ∀ j, (w l).val = (w j).val ↔ l = j :=
      fun j => ⟨fun eq => Fin.succ_injective _ (e.symm.injective (Subtype.ext eq)),
        fun eq => eq ▸ rfl⟩
    simp [Pi.smul_apply,he _ _ (w l).property,ew,t]

end OrthoRep

namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma position (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ q : Rep n d, inGeneralPosition q ∧ ∀ j, (fun i => c i * q i j) ∈ Null p := by
  classical
  obtain ⟨u,hu,span⟩ := columns hf hn hc cn
  let q : Rep n d := fun i j => u j i / c i
  refine ⟨q,?_,fun j => ?_⟩
  · intro S hs
    apply (affineIndependent_iff_of_fintype ℝ _).mpr
    intro w hw he x
    simp only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w (fun i : S => q i.val) hw (0 : Fin d → ℝ),
      vsub_eq_sub,Finset.weightedVSubOfPoint_apply,sub_zero] at he
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : S, (w i / c i) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.val
    have val (b : Fin n → ℝ) : L b = ∑ i : S, (w i / c i) * b i := by
      simp [L,LinearMap.sum_apply]
    have lc : L c = 0 := by
      rw [val]
      simpa only [div_mul_cancel₀ _ (cn _)] using hw
    have lu (j : Fin d) : L (u j) = 0 := by
      rw [val]
      have e := congrFun he j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,q] at e
      rw [← e]
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨b,hb,eb⟩ := interpolate hf hn hs (fun i => if i = x.val then c i else 0)
    obtain ⟨a,t,eq⟩ := span b hb
    have zb : L b = 0 := by
      rw [eq,map_add,map_smul,map_sum]
      simp [lc,lu]
    rw [val,sum_eq_single x] at zb
    · simpa [eb _ x.property,cn] using zb
    · intro i _ ne
      rw [eb _ i.property,ite_eq_right (fun e => ne (Subtype.ext e)),mul_zero]
    simp
  · have eq : (fun i => c i * q i j) = u j := by
      funext i
      exact mul_div_cancel₀ _ (cn i)
    rw [eq]
    exact hu j
end OrthoRep

namespace OrthoRep
open Finset Matrix
variable {n k d : ℕ} {p : Rep n k} {G : SimpleGraph (Fin n)}

lemma linked (h : highConnectivity G d) (hn : d + 1 + k = n) : Linked G k := by
  intro S big A sub ha ne
  have hc : Sᶜ.card ≤ d := by rw [card_compl,Fintype.card_fin]; omega
  have hb : (S \ A).Nonempty := by
    obtain ⟨i,hi,ni⟩ := not_subset.mp (show ¬ S ⊆ A from fun e => ne (Subset.antisymm sub e))
    exact ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
  obtain ⟨i,hi,j,hj,e⟩ := h Sᶜ A (S \ A) hc ha hb disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset sub]; ext; simp)
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,e⟩

lemma balance (p : Rep n k) (c : Fin n → ℝ) (hc : c ∈ Null p)
    (i : Fin n) : ∑ j, c j * (p i ⬝ᵥ p j) = 0 := by
  have h := congrArg (fun v => p i ⬝ᵥ v) (null_sum.mp hc)
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using h

theorem separate (hn : d + 1 + k = n) (hk : 0 < k)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (rig : ∀ q : Rep n d, inGeneralPosition q → rankRigid G q) :
    ¬ highConnectivity G d := by
  intro con
  obtain ⟨r,ho,hf⟩ := construct (linked con hn) univ
  obtain ⟨c,cm,cn⟩ := nonzero_coords hf (by omega)
  obtain ⟨q,gq,col⟩ := position hf hn cm cn
  let w := fun i j => c i * (c j * (r i ⬝ᵥ r j))
  let x : Fin n := ⟨0,by omega⟩
  apply Allocation.stress_impossible (rig q gq) hc w _ _ _ _ x
  · have li := hf {x} (subset_univ _) (by rw [card_singleton]; omega)
    have ne : r x ≠ 0 := LinearIndependent.ne_zero (⟨x,mem_singleton_self _⟩ : ↥({x} : Finset (Fin n))) li
    exact mul_ne_zero (cn _) (mul_ne_zero (cn _) (mt dotProduct_self_eq_zero.mp ne))
  · intro i j
    unfold w
    rw [dotProduct_comm (r i)]
    ring
  · intro i
    simp only [w,← mul_sum,balance r c cm,mul_zero]
  · intro i l
    have h := balance r _ (col l) i
    calc
      _ = c i * ∑ j, c j * q j l * (r i ⬝ᵥ r j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold w
        ring
      _ = 0 := by rw [h,mul_zero]
  · intro i j ne a
    simp only [w,ho _ (mem_univ i) _ (mem_univ j) ne a,mul_zero]

end OrthoRep

end
