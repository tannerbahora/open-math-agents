#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

int64_t polygonal(int sides, int64_t index) {
    return (sides-2)*index*(index-1)/2+index;
}

std::vector<int> values(int sides, int limit, bool generalized) {
    std::vector<int> result;
    for (int i=0; polygonal(sides,i)<=limit; ++i)
        result.push_back(int(polygonal(sides,i)));
    if (generalized)
        for (int i=1; polygonal(sides,-i)<=limit; ++i)
            result.push_back(int(polygonal(sides,-i)));
    std::sort(result.begin(),result.end());
    return result;
}

void test(int m, int j, const std::vector<int>& options, int limit) {
    auto start=std::chrono::steady_clock::now();
    auto g=values(m,limit,true), p=values(j,limit,false);
    std::vector<uint64_t> present(size_t(limit)/64+1);
    for (int u : g) for (int v : p) {
        if (v>limit-u) break;
        int index=u+v;
        present[index>>6] |= uint64_t(1)<<(index%64);
    }
    for (int k : options) {
        auto h=values(k,limit,false);
        int worst=0,worst_n=0,first=-1;
        for (int n=0; n<=limit; ++n) {
            unsigned z=0;
            while (z<h.size() && h[z]<=n) {
                int index=n-h[z];
                if ((present[index>>6]>>(index%64))&1) break;
                ++z;
            }
            if (z==h.size() || h[z]>n) { first=n; break; }
            if (int(z)>worst) { worst=z; worst_n=n; }
        }
        double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout<<m<<','<<j<<','<<k<<" first hole="<<first<<" cap="<<limit<<" max y="<<worst<<" at n="<<worst_n<<" elapsed="<<seconds<<std::endl;
    }
}

int main(int argc, char** argv) {
    int limit=argc>1 ? std::atoi(argv[1]) : 50000000;
    if (argc>2 && std::string(argv[2])=="listed") {
        test(5,3,{3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25,28,29,30,32,37},limit);
        test(5,4,{4,5,6,7,8,9,10,11,12,13,15,16,18,20,21,22,23,24,25,27,28,31,33,34},limit);
        test(5,5,{6,7,8,9,10,11,12,20},limit);
        test(5,6,{7,8,9,10},limit);
        test(5,7,{9,11},limit);
        test(5,8,{10},limit);
        test(5,9,{11},limit);
        test(7,3,{3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,29,30},limit);
        test(7,4,{4,5,6,7,8,9,10,11,13,14,17,19,20,23,26},limit);
        test(7,5,{6,9},limit);
        test(7,6,{7},limit);
        test(7,8,{9},limit);
        return 0;
    }
    test(5,3,{57},limit);
    test(7,3,{34,35,36,37,38,40,43},limit);
    test(7,4,{38},limit);
}
