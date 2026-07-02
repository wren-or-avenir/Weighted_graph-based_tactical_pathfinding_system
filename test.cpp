#include <iostream>
#include <vector>
#include <string>
#include <cctype>
#include <cstdlib> // 用于解决控制台输出编码不兼容的问题
using namespace std;

const int INF = 1e7;    // 用于定义无穷大，方便
const int N = 15;       // 赛场节点数量

// 地图节点
struct Spot {
    string name;  // 节点名字
    string intro; // 节点作用说明
};

// 邻接表边结构：用于替代邻接矩阵以优化空间复杂度
struct Edge {
    int to;       // 边的终点（相连的相邻节点编号）
    int weight;   // 边的权重（路径实际物理距离或时间成本）
};

// 堆节点：用于优先队列（小顶堆）内部存储的元素结构
struct HeapNode {
    int u;    // 当前节点的编号
    int dist; // 起点到当前节点 u 的累积最短距离
};

// 手写极简小顶堆 (用于优化 Dijkstra，取代传统的 O(V^2) 查找，降至 O(E log V))
struct MinHeap {
    // 使用数组模拟完全二叉树，索引从 1 开始
    HeapNode h[1000]; 
    int sz = 0; // 当前堆内元素数量

    // 入堆操作（上浮过程）
    void push(int u, int d) {
        int i = ++sz; // 新元素先放在数组末尾
        // 如果当前节点不是根节点，且其父节点 (i/2) 的距离大于当前节点的距离
        while (i > 1 && h[i / 2].dist > d) { 
            h[i] = h[i / 2]; // 父节点下沉
            i /= 2;          // 当前检查位置上移
        }
        h[i] = {u, d}; // 找到合适位置，存入新节点
    }

    // 出堆操作（弹出距离最小的节点，即堆顶元素，并进行下沉调整）
    HeapNode pop() {
        HeapNode res = h[1];       // 取出堆顶（最短距离节点）
        HeapNode last = h[sz--];   // 取出堆的最后一个元素，并将堆大小减 1
        int i = 1, child;          // i 从根节点开始向下比较
        
        // 下沉调整过程
        while (i * 2 <= sz) {
            child = i * 2; // 左子节点
            // 如果右子节点存在，且右子节点的距离小于左子节点，则将比较对象设为右子节点
            if (child != sz && h[child + 1].dist < h[child].dist) child++;
            
            // 如果最后一个元素的距离大于较小字节点的距离，则子节点上浮
            if (last.dist > h[child].dist) { 
                h[i] = h[child]; 
                i = child; 
            }
            else break; // 如果最后一个元素已经小于等于所有子节点，跳出循环
        }
        h[i] = last; // 将最后一个元素放到最终确定的平衡位置
        return res;  // 返回最小节点
    }

    // 判断堆是否为空
    bool empty() { return sz == 0; }
};

// 战术地图核心类：封装所有赛场数据和寻路算法，避免全局变量污染
class TacticalMap {
    Spot spots[N + 1];         // 存储所有节点信息的数组 (1-based)
    vector<Edge> adj[N + 1];   // 邻接表数组，adj[i] 存储节点 i 的所有相连边

    // 私有辅助方法：添加无向图的边
    void addEdge(int u, int v, int w) {
        adj[u].push_back({v, w}); // u 到 v，权重为 w
        adj[v].push_back({u, w}); // v 到 u，权重为 w (因为是无向图)
    }

    // 私有辅助方法：大小写不敏感匹配，用于模糊搜索
    bool matchIgnoreCase(string s, string key) {
        // 将原字符串和搜索关键词全部转换为小写
        for (char& c : s) c = tolower(c);
        for (char& c : key) c = tolower(c);
        // 使用 string::find 判断 key 是否是 s 的子串
        return s.find(key) != string::npos;
    }

    // 核心寻路算法：基于小顶堆优化的 Dijkstra
    // 参数说明：s(起点), t(终点), pre[](路径前驱数组), ban_u/ban_v(被屏蔽的边，用于计算次优路径)
    int dijkstra(int s, int t, int pre[], int ban_u = -1, int ban_v = -1) {
        int dis[N + 1];          // 记录起点到各点的最短距离
        int vis[N + 1] = {0};    // 访问标记数组，防止节点被重复扩展

        // 初始化所有距离为无穷大，前驱为空 (-1)
        for (int i = 1; i <= N; ++i) { 
            dis[i] = INF; 
            pre[i] = -1; 
        }
        
        dis[s] = 0; // 起点到自身的距离为 0
        MinHeap hp;
        hp.push(s, 0); // 将起点入堆

        // 当堆不为空时持续扩展
        while (!hp.empty()) {
            int u = hp.pop().u;  // 贪心策略：取出当前距离最短的节点 u
            if (vis[u]) continue; // 如果该节点已被完全处理过，则跳过 (懒惰删除法)
            vis[u] = 1;          // 标记为已处理

            // 遍历节点 u 的所有相邻边
            for (auto& edge : adj[u]) {
                int v = edge.to, w = edge.weight;
                
                // 【核心删边逻辑】如果在计算备选路径时，当前边正好是被指定屏蔽的受损边，则跳过它
                if ((u == ban_u && v == ban_v) || (u == ban_v && v == ban_u)) continue; 
                
                // 松弛操作 (Relaxation)：如果通过 u 到达 v 的距离比当前记录的更短
                if (dis[v] > dis[u] + w) {
                    dis[v] = dis[u] + w; // 更新最短距离
                    pre[v] = u;          // 记录节点 v 是由节点 u 走过来的 (用于稍后回溯完整路径)
                    hp.push(v, dis[v]);  // 将更新后的节点 v 压入堆中参与后续比较
                }
            }
        }
        return dis[t]; // 返回起点 s 到终点 t 的最终最短距离
    }

    // 私有辅助方法：根据前驱数组回溯并打印完整的机动路径
    void printPath(int pre[], int t, int dis_t) {
        vector<int> path;
        // 从终点 t 开始，顺藤摸瓜通过 pre 数组反向查找，直到起点 (-1)
        for (int v = t; v != -1; v = pre[v]) path.push_back(v);
        
        cout << "Path Nodes Count: " << path.size() << "\nPath: ";
        // 由于 path 里存的是逆序 (终点->...->起点)，打印时需要从后往前倒序输出
        for (int i = path.size() - 1; i >= 0; i--) {
            cout << spots[path[i]].name << (i ? " -> " : "\n");
        }
        cout << "Distance: " << dis_t << " m\n";
    }

public:
    // 构造函数：初始化赛场的地点信息和连通网络
    TacticalMap() {
        // 1. 录入赛场 15 个关键点名称及战术介绍
        spots[1] = {"Red_Base", "红方基地：最核心的保护单位"};
        spots[2] = {"Blue_Base", "蓝方基地：敌方核心单位"};
        spots[3] = {"Red_Outpost", "红方前哨站：提供早期视野"};
        spots[4] = {"Blue_Outpost", "蓝方前哨站：敌方视野盲区"};
        spots[5] = {"Center_Ring", "环形高地：争夺中心制高点"};
        spots[6] = {"Red_Resource", "红方资源岛：获取弹药补给"};
        spots[7] = {"Blue_Resource", "蓝方资源岛：敌方弹药补给"};
        spots[8] = {"Red_Energy", "红方能量机关：激活增益BUFF"};
        spots[9] = {"Blue_Energy", "蓝方能量机关：敌方BUFF点"};
        spots[10] = {"Sniper_Point_A", "狙击点A：适合步兵隐蔽输出"};
        spots[11] = {"Sniper_Point_B", "狙击点B：扼守主干道"};
        spots[12] = {"Highway", "主干道：机动主要路线，易受攻击"};
        spots[13] = {"Red_FlyDart", "红方飞镖阵地：发射制导武器"};
        spots[14] = {"Blue_FlyDart", "蓝方飞镖阵地：敌方制导阵地"};
        spots[15] = {"Repair_Station", "维修区：恢复机甲血量"};

        // 2. 初始化连通网 (录入边及其距离权重，构建赛场无向拓扑图)
        addEdge(1, 3, 20); addEdge(1, 6, 15); addEdge(1, 13, 10); addEdge(1, 15, 5);
        addEdge(3, 5, 30); addEdge(3, 10, 15); addEdge(6, 8, 25); addEdge(8, 5, 20);
        addEdge(5, 12, 10); addEdge(12, 11, 15); addEdge(12, 4, 30); addEdge(4, 2, 20);
        addEdge(2, 7, 15); addEdge(7, 9, 25); addEdge(9, 5, 20); addEdge(2, 14, 10);
        addEdge(10, 11, 40); addEdge(15, 6, 20);
    }

    // 交互菜单功能 1：查询所有赛场位置并查看详细信息
    void queryLocation() {
        // 先打印所有编号和地名
        for (int i = 1; i <= N; ++i) cout << "<" << i << "> " << spots[i].name << "\n";
        int x; 
        cout << "Enter number: "; 
        cin >> x;
        // 简单的越界防护，只输出有效节点的信息
        if (x >= 1 && x <= N) cout << spots[x].name << "\n" << spots[x].intro << "\n";
    }

    // 交互菜单功能 2：计算两点间的最短战术路径
    void shortestPath() {
        int s, t, pre[N + 1];
        cout << "Start: "; cin >> s; 
        cout << "End: "; cin >> t;
        
        // 防呆处理：判断输入编号是否合法，且起点不能等于终点
        if (s < 1 || s > N || t < 1 || t > N || s == t) return;
        
        int dist = dijkstra(s, t, pre);
        if (dist >= INF) cout << "[No Path]\n"; // 针对非连通图或无路可走的情况
        else printPath(pre, t, dist);
    }

    // 交互菜单功能 3：根据关键字模糊查询坐标
    void searchKeyword() {
        string key; 
        cout << "Enter keyword: "; 
        cin >> key;
        bool found = false;
        
        // 遍历所有节点，一旦匹配成功就打印
        for (int i = 1; i <= N; ++i) {
            if (matchIgnoreCase(spots[i].name, key)) {
                cout << "<" << i << "> " << spots[i].name << "\n";
                found = true;
            }
        }
        // 若没有找到任何匹配项，给出提示
        if (!found) cout << "No matching location.\n";
    }

    // 交互菜单功能 4：生成最短路径以及一条长度相等或略长的备选战术路径
    void alternativePath() {
        int s, t, pre1[N + 1], pre2[N + 1];
        cout << "Start: "; cin >> s; cout << "End: "; cin >> t;
        if (s < 1 || s > N || t < 1 || t > N) return;
        
        // 步骤 1：先算出绝对最短的原始路径
        int best = dijkstra(s, t, pre1);
        if (best >= INF) { cout << "No path.\n"; return; }
        
        cout << "\n[Shortest Tactical Path]\n";
        printPath(pre1, t, best);

        int second = INF;
        vector<int> path;
        // 提取绝对最短路径上的所有节点，放入 vector 中
        for (int v = t; v != -1; v = pre1[v]) path.push_back(v);

        // 步骤 2：删边法重算次优路径
        // 遍历最短路径上的每一段边，依次假设该段边在赛场中被封锁（屏蔽）
        for (size_t i = 1; i < path.size(); ++i) {
            int u = path[i], v = path[i - 1]; // 提取路径中相邻的两点构成一条边
            int pre_tmp[N + 1];
            
            // 重新调用 dijkstra，传入 ban_u 和 ban_v 临时屏蔽这条边
            int d = dijkstra(s, t, pre_tmp, u, v);
            
            // 如果新算出的路线连通，且距离大于等于最短路，且比记录过的备选路径要短
            if (d >= best && d < second) {
                second = d; // 更新次优路径长度
                // 将这条次优路径的前驱关系完整保存下来
                for (int k = 1; k <= N; ++k) pre2[k] = pre_tmp[k];
            }
        }

        // 步骤 3：输出次优备选路径结果
        if (second < INF) {
            cout << "\n[Equal/Second Best Alternative]\n";
            printPath(pre2, t, second);
        } else {
            // 当所有边都被删一遍也没找到别的路，说明该图两点间仅有一条单向通道
            cout << "\nNo alternative route available.\n";
        }
    }
};

int main() {
    system("chcp 65001");

    TacticalMap tm; // 实例化地图核心系统
    int op;
    
    // 主循环：维持控制台持续输入输出
    while (true) {
        cout << "=================================================\n";
        cout << "1. Query Field Location \n";          // 查询赛场地点
        cout << "2. Shortest Tactical Path\n";        // 最短战术路线
        cout << "3. Search Location by Keyword\n";    // 关键词搜索地点
        cout << "4. Shortest + Alternative Route\n";  // 最短路径与备选转移路线
        cout << "0. Exit\nSelect: ";                  // 安全退出
        cin >> op;

        // 根据用户输入路由到对应功能方法
        switch (op) {
            case 1: tm.queryLocation(); break;
            case 2: tm.shortestPath(); break;
            case 3: tm.searchKeyword(); break;
            case 4: tm.alternativePath(); break;
            case 0: return 0; // 输入 0 时程序跳出循环，结束进程
            default: break;   // 无效输入不作处理，重新打印菜单
        }
    }
    return 0;
}