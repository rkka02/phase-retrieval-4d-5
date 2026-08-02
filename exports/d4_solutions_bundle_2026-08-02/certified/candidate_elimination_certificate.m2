-- 자동 생성 (2026-08-02): frames/frame_d4_m11_evolved_candidate.json 에 대한
-- Vinzant 원증명 route 인증서. 생성기: 세션 스크립트, 원본 템플릿:
-- vinzant_elimination_reproduction.m2 (published-eliminant 비교만 제거).
-- Exact modern replay of Cynthia Vinzant's d=4, m=11 certificate.
-- Paper: arXiv:1502.04656.  This is the original construction rewritten to
-- use the current RealRoots package rather than the obsolete realroots2 package.
-- 2026-08-02: renamed the formal imaginary unit ii -> jj; in Macaulay2 1.26 `ii`
-- is the built-in numeric imaginary unit and cannot be a polynomial variable.

needsPackage "RealRoots";

-- Real Hermitian coordinates.  The variable order matches Vinzant's code.
S = QQ[
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),
    X_(2,2),X_(2,3),X_(2,4),X_(3,3),X_(4,4),
    Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4),X_(3,4),Y_(3,4)
    ];

-- Build Q over QQ(i), then descend the determinantal ideal back to QQ.
kk = frac(QQ[jj]/ideal(jj^2+1));
R = kk[
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),
    X_(2,2),X_(2,3),X_(2,4),X_(3,3),X_(4,4),
    Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4),X_(3,4),Y_(3,4)
    ];
con = map(R,R,{jj => -jj});

Q = matrix(R, {
    {X_(1,1), X_(1,2)+jj*Y_(1,2), X_(1,3)+jj*Y_(1,3), X_(1,4)+jj*Y_(1,4)},
    {X_(1,2)-jj*Y_(1,2), X_(2,2), X_(2,3)+jj*Y_(2,3), X_(2,4)+jj*Y_(2,4)},
    {X_(1,3)-jj*Y_(1,3), X_(2,3)-jj*Y_(2,3), X_(3,3), X_(3,4)+jj*Y_(3,4)},
    {X_(1,4)-jj*Y_(1,4), X_(2,4)-jj*Y_(2,4), X_(3,4)-jj*Y_(3,4), X_(4,4)}
    });

rk2R = minors(3,Q);
rk2 = ideal(sub(mingens rk2R,S));
if not (rk2R == sub(rk2,R)) then error "rank<=2 ideal did not descend to QQ";

V = {
    {38+36*jj,1-27*jj,64,-30+26*jj},
    {-4-31*jj,57+11*jj,-14+42*jj,64},
    {3-13*jj,-48-25*jj,-47+18*jj,64},
    {45+25*jj,64,-22-40*jj,27+5*jj},
    {18+33*jj,64,-30+32*jj,-19+17*jj},
    {14+11*jj,64,33-6*jj,-10-23*jj},
    {7-15*jj,64,16+38*jj,32-12*jj},
    {64,16-61*jj,51+14*jj,-8+52*jj},
    {-27-33*jj,38+2*jj,39+13*jj,64},
    {42+21*jj,64,-22-14*jj,-59+2*jj},
    {-18+23*jj,64,7-51*jj,51-29*jj}
    };

LinR = V/(v -> (
    matrix{{con(v#0),con(v#1),con(v#2),con(v#3)}}
    * Q * transpose(matrix{v})
    )_(0,0));
use S;
L = ideal(sub(matrix{LinR},S));
pts = rk2 + L;

print "PHASEVERIFY_BEGIN";
print "SYSTEM=EVOLVED_D4_M11_GRID64_ELIMINATION_ROUTE";
dimPts = dim pts;
degPts = degree pts;
print ("CONE_DIMENSION=" | toString dimPts);
print ("CONE_DEGREE=" | toString degPts);

projPts = eliminate({
    X_(1,1),X_(1,2),X_(1,3),X_(1,4),X_(2,2),X_(2,3),X_(2,4),
    X_(3,3),X_(4,4),Y_(1,2),Y_(1,3),Y_(1,4),Y_(2,3),Y_(2,4)
    }, pts);
f = (mingens projPts)_(0,0);
eliminantDegree = first degree f;
print ("ELIMINANT_DEGREE=" | toString eliminantDegree);

T = QQ[u];
mm = map(T,S,{0,0,0,0,0,0,0,0,0,0,0,0,0,0,u,1});
F = mm(f);
affineDegree = first degree F;
rc = realCount F;
print ("AFFINE_PATCH_DEGREE=" | toString affineDegree);
print ("AFFINE_PATCH_REAL_ROOT_COUNT=" | toString rc);

-- Cover y34=0 by setting each homogeneous coordinate in turn equal to one.
xyvar = flatten entries vars S;
patchFailures = select(
    xyvar,
    Z -> not ((pts + ideal(Y_(3,4), Z-1)) == ideal(1_S))
    );
print ("Y34_ZERO_PATCH_FAILURE_COUNT=" | toString(#patchFailures));  -- toString #x 는 인덱싱으로 파싱됨 (2026-08-02)
print ("Y34_ZERO_PATCH_FAILURE_VARIABLES=" | toString patchFailures);

if dimPts == 1 and degPts == 20 and eliminantDegree == 20 and
   affineDegree == eliminantDegree and rc == 0 and #patchFailures == 0 then
    print "STATUS=PASS_CANDIDATE_CERTIFICATE"
else
    print "STATUS=FAIL_OR_INCONCLUSIVE";
print "PHASEVERIFY_END";
