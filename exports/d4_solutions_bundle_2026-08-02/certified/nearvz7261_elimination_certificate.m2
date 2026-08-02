-- 자동 생성 (2026-08-02): frames/frame_d4_m11_nearvz7261.json 에 대한
-- Vinzant 원증명 route 인증서. 생성기: verifier/certify_d4_candidate.py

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
    {48,16+4*jj,-23-17*jj,8+2*jj},
    {-22-3*jj,-43+17*jj,-4+2*jj,48},
    {48,-1-17*jj,-25+7*jj,-14-8*jj},
    {-18-11*jj,48,-12-5*jj,-45},
    {-23+18*jj,48,-16+5*jj,-19-21*jj},
    {48,15-41*jj,-36+23*jj,-2-24*jj},
    {-29+15*jj,-24-11*jj,-16+15*jj,48},
    {48,-9,-7-11*jj,-14+7*jj},
    {48,5+17*jj,35-25*jj,-23-19*jj},
    {41+jj,3+14*jj,48,32+6*jj},
    {23+15*jj,27-32*jj,-4-30*jj,48}
    };

LinR = V/(v -> (
    matrix{{con(v#0),con(v#1),con(v#2),con(v#3)}}
    * Q * transpose(matrix{v})
    )_(0,0));
use S;
L = ideal(sub(matrix{LinR},S));
pts = rk2 + L;

print "PHASEVERIFY_BEGIN";
print "SYSTEM=EVOLVED_D4_M11_NEARVZ7261_GRID48_ELIMINATION_ROUTE";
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
